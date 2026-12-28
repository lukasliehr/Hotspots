import HotSpots.Gaussian.SphereProbability
import HotSpots.Sobolev.WeakGradient.SmoothGradient
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Normalization onto the unit sphere and its differential away from zero. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace HotSpots.SphereAnalysis

variable {d : ℕ}

def normalize (x : Space d) : Space d := ‖x‖⁻¹ • x

@[simp] theorem normalize_zero : normalize (0 : Space d) = 0 := by simp [normalize]

theorem norm_normalize {x : Space d} (hx : x ≠ 0) : ‖normalize x‖ = 1 := by
  rw [normalize, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem normalize_mem_sphere {x : Space d} (hx : x ≠ 0) :
    normalize x ∈ sphere (0 : Space d) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_normalize hx

theorem norm_smul_normalize (x : Space d) : ‖x‖ • normalize x = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [normalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem normalize_sphere (u : Polar.UnitSphere d) : normalize (u : Space d) = u := by
  have hn : ‖(u : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  simp [normalize, hn]

theorem normalize_pos_smul {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere d) :
    normalize (r • (u : Space d)) = u := by
  have hn : ‖(u : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  simp only [normalize, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem normalize_scaled_distance (x : Space d) {y : Space d} (hy : y ≠ 0) :
    ‖x‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x - y‖ := by
  calc
    _ = ‖‖x‖ • (normalize x - normalize y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_norm]
    _ = ‖(x - y) + (‖y‖ - ‖x‖) • normalize y‖ := by
      congr 1
      rw [smul_sub, norm_smul_normalize, sub_smul, norm_smul_normalize]
      abel
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • normalize y‖ := norm_add_le _ _
    _ = ‖x - y‖ + |‖y‖ - ‖x‖| := by
      rw [norm_smul, Real.norm_eq_abs, norm_normalize hy, mul_one]
    _ ≤ _ := by
      have hh := abs_norm_sub_norm_le y x
      rw [norm_sub_rev] at hh
      linarith

theorem norm_hasFDerivAt {x : Space d} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space d => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have he : (fun y : Space d => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [he, Real.sqrt_sq (norm_nonneg x)] at hh
  have hc : (1 / (2 * ‖x‖)) • (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hc] at hh
  exact hh

end HotSpots.SphereAnalysis
