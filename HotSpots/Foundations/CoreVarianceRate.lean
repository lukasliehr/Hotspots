import HotSpots.Foundations.CoreVarianceGap

/-! Explicit common error for the two actual anisotropic core coefficients. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots.CoreVariance

def rateConstant (D L : ℝ) : ℝ :=
  max (baseline⁻¹ * Real.exp (16 * D) * (16 * D + 6 * L)) (6 + L)

theorem exp_sub_one_le (t : ℝ) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos t).ne'] at h
  nlinarith

theorem inverse_dimension_le {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ ∧ (n : ℝ)⁻¹ ≤ 1 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hr := CoreMarginal.sqrt_ge_two hn
  constructor
  · apply (inv_le_inv₀ (by linarith) (by linarith)).mpr
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  · apply (inv_le_one₀ (by linarith : (0 : ℝ) < n)).mpr
    linarith

theorem transverse_coefficient_error_bound {L : ℝ} (hL : 0 ≤ L) {n : ℕ}
    (hn : 4 ≤ n) (hLn : L ≤ Real.sqrt (n : ℝ)) :
    transverseConstant L n - (1 / 2 : ℝ) ≤ (6 + L) / Real.sqrt (n : ℝ) := by
  have hm := (CoreMarginal.constant_bounds hL hn hLn).2
  have he := (CoreMarginal.constant_error hL hn hLn).2
  have h := mul_le_mul_of_nonneg_right hm
    (inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ)))
  dsimp [transverseConstant]
  simp only [div_eq_mul_inv] at he ⊢
  nlinarith

theorem axial_coefficient_error_bound {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    {n : ℕ} (hn : 4 ≤ n) (hLn : L ≤ Real.sqrt (n : ℝ)) :
    axialConstant D L n - baseline⁻¹ ≤
      (baseline⁻¹ * Real.exp (16 * D) * (16 * D + 6 * L)) / Real.sqrt (n : ℝ) := by
  let s := (Real.sqrt (n : ℝ))⁻¹
  let t := 16 * D / (n : ℝ)
  let E := Real.exp (16 * D)
  have hs : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hdim := inverse_dimension_le hn
  have ht : t ≤ 16 * D * s := by
    exact mul_le_mul_of_nonneg_left hdim.1 (by positivity)
  have ht₁ : t ≤ 16 * D := by
    simpa only [t, div_eq_mul_inv, mul_one] using mul_le_mul_of_nonneg_left hdim.2
      (show 0 ≤ 16 * D by positivity)
  have hE : Real.exp t ≤ E := Real.exp_le_exp.mpr ht₁
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have he : Real.exp t - 1 ≤ E * (16 * D * s) := by
    calc
      _ ≤ t * Real.exp t := exp_sub_one_le t
      _ ≤ (16 * D * s) * E := mul_le_mul ht hE (Real.exp_pos _).le (by positivity)
      _ = _ := mul_comm _ _
  have hc : coupling L n ≤ 2 * L * s := by
    have h := mul_le_mul_of_nonneg_left hdim.1 hL
    dsimp [coupling, s] at *
    nlinarith
  have hm := CoreMarginal.constant_bounds hL hn hLn
  have hm0 : 0 ≤ CoreMarginal.constant L n := by linarith [hm.1]
  have hmc : CoreMarginal.constant L n * coupling L n ≤ 6 * L * s := by
    have h := mul_le_mul hm.2 hc (coupling_nonneg hL n) (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith
  have hec : Real.exp t * (CoreMarginal.constant L n * coupling L n) ≤ E * (6 * L * s) :=
    mul_le_mul hE hmc (mul_nonneg hm0 (coupling_nonneg hL n)) hE0
  have hsum := mul_le_mul_of_nonneg_left (add_le_add he hec) (inv_pos.mpr baseline_pos).le
  have hi : (axialGap D n)⁻¹ = baseline⁻¹ * Real.exp t := by
    dsimp [axialGap, t]
    rw [mul_inv_rev, neg_mul, Real.exp_neg]
    simp only [inv_inv]
    congr 2
    ring
  rw [axialConstant, hi]
  change _ ≤ baseline⁻¹ * E * (16 * D + 6 * L) * s
  nlinarith only [hsum]

theorem error_rate {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    {n : ℕ} (hn : 4 ≤ n) (hLn : L ≤ Real.sqrt (n : ℝ)) :
    0 ≤ error D L n ∧ error D L n ≤ rateConstant D L / Real.sqrt (n : ℝ) := by
  refine ⟨(coefficient_errors_nonneg hD hL hn hLn).1.trans (le_max_left _ _), ?_⟩
  apply max_le
  · exact (axial_coefficient_error_bound hD hL hn hLn).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · exact (transverse_coefficient_error_bound hL hn hLn).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

theorem error_rate_eventually {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ error D L n ∧ error D L n ≤ rateConstant D L / Real.sqrt (n : ℝ) := by
  filter_upwards [CoreMarginal.eventual_dimension_bounds L] with n hn
  exact error_rate hD hL hn.1 hn.2

end HotSpots.CoreVariance
