import HotSpots.Foundations.SphereNormalization

/-! The actual orthogonal projection onto the tangent plane of the unit sphere. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace HotSpots.SphereAnalysis

variable {d : ℕ}

def tangentProjection (u : Polar.UnitSphere d) : Space d →L[ℝ] Space d :=
  ContinuousLinearMap.id ℝ (Space d) - (innerSL ℝ (u : Space d)).smulRight (u : Space d)

theorem tangentProjection_apply (u : Polar.UnitSphere d) (v : Space d) :
    tangentProjection u v = v - inner ℝ (u : Space d) v • (u : Space d) := rfl

theorem sphere_norm (u : Polar.UnitSphere d) : ‖(u : Space d)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.2

theorem sphere_ne_zero (u : Polar.UnitSphere d) : (u : Space d) ≠ 0 := by
  intro h
  have hh := sphere_norm u
  rw [h, norm_zero] at hh
  exact zero_ne_one hh

theorem sphere_inner_self (u : Polar.UnitSphere d) : inner ℝ (u : Space d) (u : Space d) = 1 := by
  rw [real_inner_self_eq_norm_sq, sphere_norm, one_pow]

theorem inner_tangentProjection (u : Polar.UnitSphere d) (v : Space d) :
    inner ℝ (u : Space d) (tangentProjection u v) = 0 := by
  rw [tangentProjection_apply, inner_sub_right, real_inner_smul_right, sphere_inner_self, mul_one, sub_self]

theorem tangentProjection_inner (u : Polar.UnitSphere d) (v w : Space d) :
    inner ℝ (tangentProjection u v) w = inner ℝ v (tangentProjection u w) := by
  simp only [tangentProjection_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v (u : Space d)]
  ring

theorem norm_radial_add_tangent (u : Polar.UnitSphere d) (a : ℝ) (v : Space d) :
    ‖a • (u : Space d) + tangentProjection u v‖ ^ 2 = a ^ 2 + ‖tangentProjection u v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, inner_tangentProjection, mul_zero,
    mul_zero, add_zero, norm_smul, Real.norm_eq_abs, sphere_norm, mul_one, sq_abs]

def tangentialGradient (f : Space d → ℝ) (u : Polar.UnitSphere d) : Space d :=
  tangentProjection u (gradient f u)

theorem tangentialGradient_apply (f : Space d → ℝ) (u : Polar.UnitSphere d) :
    tangentialGradient f u = gradient f u - inner ℝ (u : Space d) (gradient f u) • (u : Space d) := rfl

end HotSpots.SphereAnalysis
