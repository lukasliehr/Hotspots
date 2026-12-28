import HotSpots.Core.Detector.GaussianMixtureLowerBound

/-! Actual differentiability, integrability, and uniform slope bounds for the mixtures. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace HotSpots.Detector

theorem mixture_hasDerivAt {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) (r : ℝ) :
    HasDerivAt (mixture m v) ((n : ℝ)⁻¹ * ∑ i, gaussianSlope (m i) v r) r := by
  exact (HasDerivAt.fun_sum (fun i _ => gaussian_hasDerivAt (m i) v r)).const_mul _

theorem mixture_continuous {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) : Continuous (mixture m v) :=
  continuous_iff_continuousAt.mpr (fun r => (mixture_hasDerivAt m v r).continuousAt)

theorem mixture_deriv_bound {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {vmin : ℝ} (hvmin : 0 < vmin) {v : ℝ≥0}
    (hvl : vmin ≤ v) (hvu : (v : ℝ) ≤ 4) (r : ℝ) :
    |deriv (mixture m v) r| ≤ slopeBound vmin := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [(mixture_hasDerivAt m v r).deriv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i, |gaussianSlope (m i) v r| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, slopeBound vmin := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum (fun i _ => gaussian_slope_bound hvmin hvl hvu (m i) r)
    _ = _ := by simp [hnR.ne']

theorem mixture_lipschitz {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    {vmin : ℝ} (hvmin : 0 < vmin) {v : ℝ≥0}
    (hvl : vmin ≤ v) (hvu : (v : ℝ) ≤ 4) :
    LipschitzWith ⟨slopeBound vmin, (slopeBound_pos hvmin).le⟩ (mixture m v) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun r => (mixture_hasDerivAt m v r).differentiableAt)
  intro r
  change ‖deriv (mixture m v) r‖ ≤ slopeBound vmin
  rw [Real.norm_eq_abs]
  exact mixture_deriv_bound hn m hvmin hvl hvu r

theorem mixture_nonneg {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) (r : ℝ) : 0 ≤ mixture m v r := by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun i _ => gaussianPDFReal_nonneg (m i) v r)

theorem mixture_integrable {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) : Integrable (mixture m v) := by
  exact (integrable_finsetSum _ (fun i _ => integrable_gaussianPDFReal (m i) v)).const_mul _

theorem mixture_integral {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ r, mixture m v r) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold mixture
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_gaussianPDFReal (m i) v)]
  simp only [integral_gaussianPDFReal_eq_one _ hv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hnR]

end HotSpots.Detector
