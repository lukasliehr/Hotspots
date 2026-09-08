import HotSpots.Foundations.SphereNormalizationDerivative

/-! The homogeneous extension has its exact gradient; the tangential derivative
is independent of the ambient extension used to define it. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace HotSpots.SphereAnalysis

variable {d : ℕ} {f g : Space d → ℝ}

def homogeneous (f : Space d → ℝ) (x : Space d) : ℝ := ‖x‖ * f (normalize x)

@[simp] theorem homogeneous_zero (f : Space d → ℝ) : homogeneous f 0 = 0 := by
  simp [homogeneous]

theorem homogeneous_pos_smul {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere d) :
    homogeneous f (r • (u : Space d)) = r * f u := by
  rw [homogeneous, norm_pos_smul hr u, normalize_pos_smul hr u]

theorem homogeneous_congr (hfg : EqOn f g (sphere (0 : Space d) 1)) : homogeneous f = homogeneous g := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · unfold homogeneous
    rw [hfg (normalize_mem_sphere hx)]

theorem homogeneous_fderiv {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere d)
    (hf : DifferentiableAt ℝ f (u : Space d)) (v : Space d) :
    fderiv ℝ (homogeneous f) (r • (u : Space d)) v =
      f u * inner ℝ (u : Space d) v + fderiv ℝ f u (tangentProjection u v) := by
  have hf' : HasFDerivAt f (fderiv ℝ f u) (normalize (r • (u : Space d))) := by
    rw [normalize_pos_smul hr u]
    exact hf.hasFDerivAt
  have hh := (norm_hasFDerivAt_pos_smul hr u).mul
    (hf'.comp (r • (u : Space d)) (normalize_hasFDerivAt_pos_smul hr u))
  change HasFDerivAt (homogeneous f) _ _ at hh
  rw [hh.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Function.comp_apply, norm_pos_smul hr u, normalize_pos_smul hr u, map_smul, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  ring

theorem homogeneous_gradient {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere d)
    (hf : DifferentiableAt ℝ f (u : Space d)) :
    gradient (homogeneous f) (r • (u : Space d)) = f u • (u : Space d) + tangentialGradient f u := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, homogeneous_fderiv hr u hf, inner_add_left, real_inner_smul_left]
  unfold tangentialGradient
  rw [tangentProjection_inner, inner_gradient_left]

theorem homogeneous_gradient_norm_sq {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere d)
    (hf : DifferentiableAt ℝ f (u : Space d)) :
    ‖gradient (homogeneous f) (r • (u : Space d))‖ ^ 2 =
      (f u) ^ 2 + ‖tangentialGradient f u‖ ^ 2 := by
  rw [homogeneous_gradient hr u hf]
  exact norm_radial_add_tangent u (f u) (gradient f u)

theorem tangentialGradient_congr (hfg : EqOn f g (sphere (0 : Space d) 1))
    (u : Polar.UnitSphere d) (hf : DifferentiableAt ℝ f (u : Space d))
    (hg : DifferentiableAt ℝ g (u : Space d)) : tangentialGradient f u = tangentialGradient g u := by
  have hf' := homogeneous_gradient zero_lt_one u hf
  have hg' := homogeneous_gradient zero_lt_one u hg
  simp only [one_smul] at hf' hg'
  have he : gradient (homogeneous f) (u : Space d) = gradient (homogeneous g) (u : Space d) := by
    rw [homogeneous_congr hfg]
  rw [hf', hg', hfg u.2] at he
  exact add_left_cancel he

end HotSpots.SphereAnalysis
