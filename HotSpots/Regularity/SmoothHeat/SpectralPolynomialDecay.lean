import HotSpots.Heat.Semigroup.SpectralHeatSemigroup

/-! Uniform scalar bounds for every polynomial spectral multiplier on a
positive time strip. The estimate is elementary and has no spectral counting
hypothesis. -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace HotSpots.Spectral

def polynomialBound (k : ℕ) (s : ℝ) : ℝ := (k.factorial : ℝ) / s ^ k

theorem polynomialBound_nonneg (k : ℕ) {s : ℝ} (hs : 0 < s) :
    0 ≤ polynomialBound k s := by unfold polynomialBound; positivity

theorem polynomial_exp_le (k : ℕ) {s t z : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hz : 0 ≤ z) : z ^ k * Real.exp (-t * z) ≤ polynomialBound k s := by
  have hf : (0 : ℝ) < k.factorial := by positivity
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (s * z) (mul_nonneg hs.le hz) k)
  have hb : (s * z) ^ k * Real.exp (-(s * z)) ≤ (k.factorial : ℝ) := by
    calc
      _ ≤ (Real.exp (s * z) * (k.factorial : ℝ)) * Real.exp (-(s * z)) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = (k.factorial : ℝ) := by rw [mul_right_comm, ← Real.exp_add]; simp
  have he : Real.exp (-t * z) ≤ Real.exp (-(s * z)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  apply (le_div_iff₀ (pow_pos hs k)).mpr
  calc
    (z ^ k * Real.exp (-t * z)) * s ^ k ≤
        (z ^ k * Real.exp (-(s * z))) * s ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (pow_nonneg hz k)) (pow_nonneg hs.le k)
    _ = (s * z) ^ k * Real.exp (-(s * z)) := by rw [mul_pow]; ring
    _ ≤ (k.factorial : ℝ) := hb

def heatJetFactor (k : ℕ) (z t : ℝ) : ℝ := (-z) ^ k * Real.exp (-t * z)

theorem heatJetFactor_deriv (k : ℕ) (z t : ℝ) :
    HasDerivAt (heatJetFactor k z) (heatJetFactor (k + 1) z t) t := by
  have h := (((hasDerivAt_id t).neg.mul_const z).exp).const_mul ((-z) ^ k)
  change HasDerivAt (fun y => (-z) ^ k * Real.exp (-y * z))
    ((-z) ^ (k + 1) * Real.exp (-t * z)) t
  have he : (-z) ^ (k + 1) * Real.exp (-t * z) =
      (-z) ^ k * (Real.exp (-t * z) * (-1 * z)) := by rw [pow_succ]; ring
  rw [he]
  exact h

theorem heatJetFactor_smooth (k : ℕ) (z : ℝ) : ContDiff ℝ ∞ (heatJetFactor k z) := by
  unfold heatJetFactor
  fun_prop

theorem heatJetFactor_bound (k : ℕ) {s t z : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hz : 0 ≤ z) : ‖heatJetFactor k z t‖ ≤ polynomialBound k s := by
  simpa only [heatJetFactor, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hz,
    Real.norm_of_nonneg (Real.exp_pos _).le] using polynomial_exp_le k hs hst hz

theorem heatJetFactor_power_bound (k j : ℕ) {s t z : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hz : 0 ≤ z) : ‖heatJetFactor k z t * z ^ j‖ ≤ polynomialBound (k + j) s := by
  have he : ‖heatJetFactor k z t * z ^ j‖ = z ^ (k + j) * Real.exp (-t * z) := by
    simp only [heatJetFactor, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hz,
      Real.norm_of_nonneg (Real.exp_pos _).le, pow_add]
    ring
  rw [he]
  exact polynomial_exp_le (k + j) hs hst hz

end HotSpots.Spectral
