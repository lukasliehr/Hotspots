import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact exponential block integrals and a finite geometric bound, including
the zero parameter and the empty sum. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Finset
namespace HotSpots

theorem integral_exp_derivative (μ a b : ℝ) :
    (∫ t in a..b, μ * Real.exp (μ * t)) = Real.exp (μ * b) - Real.exp (μ * a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
  · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable a b

theorem exponential_block_integral (μ T δ : ℝ) (n : ℕ) :
    (∫ t in (n : ℝ) * T..((n + 1 : ℕ) : ℝ) * T, δ ^ n * (μ * Real.exp (μ * t))) =
      (Real.exp (μ * T) - 1) * (δ * Real.exp (μ * T)) ^ n := by
  rw [intervalIntegral.integral_const_mul, integral_exp_derivative]
  have he (k : ℕ) : Real.exp (μ * ((k : ℝ) * T)) = Real.exp (μ * T) ^ k := by
    rw [show μ * ((k : ℝ) * T) = (k : ℝ) * (μ * T) by ring, Real.exp_nat_mul]
  rw [he, he, pow_succ, mul_pow]
  ring

theorem finite_geometric_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (∑ n ∈ range N, q ^ n) ≤ (1 - q)⁻¹ := by
  rw [← one_div (1 - q)]
  apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
  rw [geom_sum_mul_neg]
  simpa only [one_div] using sub_le_self (1 : ℝ) (pow_nonneg hq N)

theorem exponential_block_sum_le {μ T δ : ℝ} (hμ : 0 ≤ μ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hsmall : δ * Real.exp (μ * T) < 1) (N : ℕ) :
    (∑ n ∈ range N, ∫ t in (n : ℝ) * T..((n + 1 : ℕ) : ℝ) * T,
      δ ^ n * (μ * Real.exp (μ * t))) ≤
        (Real.exp (μ * T) - 1) / (1 - δ * Real.exp (μ * T)) := by
  simp_rw [exponential_block_integral, ← mul_sum]
  have hE : 0 ≤ Real.exp (μ * T) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hμ hT))
  exact mul_le_mul_of_nonneg_left
    (finite_geometric_le (mul_nonneg hδ (Real.exp_pos _).le) hsmall N) hE

theorem subcritical_heat_bound_algebra {E δ : ℝ} (hsmall : δ * E < 1) :
    1 + (E - 1) / (1 - δ * E) = E * (1 - δ) / (1 - δ * E) := by
  apply (eq_div_iff (sub_pos.mpr hsmall).ne').mpr
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr hsmall).ne']
  ring

theorem subcritical_heat_bound_weaken {E F δ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hEF : E ≤ F) (hsmall : δ * F < 1) :
    E * (1 - δ) / (1 - δ * E) ≤ F / (1 - δ * F) := by
  have he : 0 < 1 - δ * E := by nlinarith
  have hf : 0 < 1 - δ * F := sub_pos.mpr hsmall
  calc
    _ ≤ E / (1 - δ * E) := (div_le_div_iff_of_pos_right he).mpr (by nlinarith)
    _ ≤ F / (1 - δ * F) := (div_le_div_iff₀ he hf).mpr (by nlinarith)

end HotSpots
