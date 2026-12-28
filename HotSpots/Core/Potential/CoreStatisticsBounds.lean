import HotSpots.Core.Potential.CoreStatistics

/-! Dimension bounds for the first derivative of the actual statistic map. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff NNReal BigOperators

namespace HotSpots.CoreStatistics

variable {n : ℕ}

def firstConstants (R : ℝ) (L : ℝ≥0) : Fin 3 → ℝ := ![2 * R, L, 2 * R]

def firstScale (R : ℝ) (L : ℝ≥0) : ℝ := Real.sqrt (8 * R ^ 2 + (L : ℝ) ^ 2)

theorem first_constants_nonneg {R : ℝ} (hR : 0 ≤ R) (L : ℝ≥0) (i : Fin 3) :
    0 ≤ firstConstants R L i := by
  fin_cases i
  · exact mul_nonneg (by norm_num) hR
  · exact L.coe_nonneg
  · exact mul_nonneg (by norm_num) hR

theorem first_constants_sq (R : ℝ) (L : ℝ≥0) :
    (∑ i : Fin 3, firstConstants R L i ^ 2) = 8 * R ^ 2 + (L : ℝ) ^ 2 := by
  norm_num [firstConstants, Fin.sum_univ_succ]
  ring

theorem rows_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {L : ℝ≥0}
    (hL : ∀ r, |deriv ψ r| ≤ (L : ℝ)) (hn : 0 < n) {R : ℝ}
    {y : Space n} (hy : ‖y‖ ≤ R * Real.sqrt n) (i : Fin 3) :
    ‖rows ψ y i‖ ≤ firstConstants R L i * (Real.sqrt n)⁻¹ := by
  fin_cases i
  · change ‖fderiv ℝ (Empirical.average (fun r : ℝ => r ^ 2)) y‖ ≤ 2 * R * (Real.sqrt n)⁻¹
    rw [← norm_gradient_eq_fderiv]
    simpa only [div_eq_mul_inv] using Empirical.square_gradient_bound hn hy
  · change ‖fderiv ℝ (Empirical.average ψ) y‖ ≤ (L : ℝ) * (Real.sqrt n)⁻¹
    rw [← norm_gradient_eq_fderiv]
    simpa only [div_eq_mul_inv] using Empirical.gradient_bound hn
      (fun i => hψ.differentiable one_ne_zero (y i)) L.coe_nonneg (fun i => hL (y i))
  · change ‖fderiv ℝ (Empirical.average Clipping.excess) y‖ ≤ 2 * R * (Real.sqrt n)⁻¹
    rw [← norm_gradient_eq_fderiv]
    simpa only [div_eq_mul_inv] using Empirical.excess_gradient_bound hn hy

theorem fderiv_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {L : ℝ≥0}
    (hL : ∀ r, |deriv ψ r| ≤ (L : ℝ)) (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    {y : Space n} (hy : ‖y‖ ≤ R * Real.sqrt n) :
    ‖fderiv ℝ (statistics ψ) y‖ ≤ firstScale R L / Real.sqrt n := by
  rw [(hasFDerivAt hψ y).fderiv]
  have h := EuclideanAssembly.norm_assemble_le_mul (first_constants_nonneg hR L)
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) (rows_bound hψ hL hn hy)
  rw [first_constants_sq] at h
  simpa only [firstScale, div_eq_mul_inv] using h

theorem firstScale_three (L : ℝ≥0) : firstScale 3 L = Real.sqrt (72 + (L : ℝ) ^ 2) := by
  norm_num [firstScale]

end HotSpots.CoreStatistics
