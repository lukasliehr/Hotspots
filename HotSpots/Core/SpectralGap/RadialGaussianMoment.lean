import HotSpots.Core.SpectralGap.RadialGaussianMeasure

/-! The exact truncated radial second moment, including its boundary correction. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.RadialGaussian

theorem boundary_hasDerivAt {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    HasDerivAt (fun x => x ^ n * Real.exp (-(x ^ 2)))
      ((n : ℝ) * density n r - 2 * (density n r * r ^ 2)) r := by
  convert! ((hasDerivAt_id r).pow n).mul (((hasDerivAt_id r).pow 2).neg.exp) using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp only [density, Nat.succ_sub_one, Nat.cast_succ, Nat.succ_eq_add_one, pow_succ,
    Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, id_eq]
  ring

theorem second_moment_identity {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    2 * (∫ r in Ioo 0 R, density n r * r ^ 2) =
      (n : ℝ) * mass n R - R ^ n * Real.exp (-(R ^ 2)) := by
  have hcont : Continuous (fun r => (n : ℝ) * density n r - 2 * (density n r * r ^ 2)) := by
    unfold density
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := R) (fun r _ => boundary_hasDerivAt hn r) (hcont.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_of_le hR.le, ← restrict_Ioo_eq_restrict_Ioc] at hi
  have h₂ : Integrable (fun r => density n r * r ^ 2) (volume.restrict (Ioo 0 R)) :=
    ((density_continuous n).mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_sub ((density_integrable n R).const_mul _) (h₂.const_mul _),
    integral_const_mul, integral_const_mul] at hi
  have hn0 : n ≠ 0 := by omega
  simp only [zero_pow hn0, zero_mul, sub_zero] at hi
  unfold mass
  linarith

theorem second_moment {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (∫ r, r ^ 2 ∂probability n hR) =
      (n : ℝ) / 2 - R ^ n * Real.exp (-(R ^ 2)) / (2 * mass n R) := by
  rw [probability_integral]
  simp only [smul_eq_mul]
  have hi := second_moment_identity hn hR
  have hm := (mass_pos n hR).ne'
  field_simp
  nlinarith [hi]

theorem second_moment_le {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (∫ r, r ^ 2 ∂probability n hR) ≤ (n : ℝ) / 2 := by
  rw [second_moment hn hR]
  exact sub_le_self _ (div_nonneg (mul_nonneg (pow_nonneg hR.le _) (Real.exp_pos _).le)
    (mul_pos (by norm_num) (mass_pos n hR)).le)

end HotSpots.RadialGaussian
