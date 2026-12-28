import HotSpots.Core.Detector.DetectorLowerBound

/-! Uniform derivative and Lipschitz bounds for Gaussian densities with bounded variance. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HotSpots.Detector

def gaussianSlope (m : ℝ) (v : ℝ≥0) (r : ℝ) : ℝ :=
  -((r - m) / v) * gaussianPDFReal m v r

theorem gaussian_hasDerivAt (m : ℝ) (v : ℝ≥0) (r : ℝ) :
    HasDerivAt (gaussianPDFReal m v) (gaussianSlope m v r) r := by
  have h := (((((hasDerivAt_id r).sub_const m).fun_pow 2).neg.div_const
    (2 * (v : ℝ))).exp).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
  unfold gaussianSlope gaussianPDFReal
  convert h using 1 <;> first | rfl | (dsimp; ring)

theorem gaussian_tail_bound {v : ℝ} (hv : 0 < v) (z : ℝ) :
    |z| * Real.exp (-z ^ 2 / (2 * v)) ≤ 1 + 2 * v := by
  let q := z ^ 2 / (2 * v)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqexp : q * Real.exp (-q) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right
      (show q ≤ Real.exp q by linarith [Real.add_one_le_exp q]) (Real.exp_pos (-q)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have he : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have hsq : z ^ 2 * Real.exp (-q) ≤ 2 * v := by
    have h := mul_le_mul_of_nonneg_left hqexp (by positivity : 0 ≤ 2 * v)
    have hqeq : 2 * v * q = z ^ 2 := by dsimp [q]; field_simp
    nlinarith
  have hz : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1 / 2), sq_abs z]
  have h := mul_le_mul_of_nonneg_right hz (Real.exp_pos (-q)).le
  have heq : -z ^ 2 / (2 * v) = -q := by dsimp [q]; ring
  rw [heq]
  nlinarith

def slopeBound (vmin : ℝ) : ℝ := (Real.sqrt (2 * Real.pi * vmin))⁻¹ * vmin⁻¹ * 9

theorem slopeBound_pos {vmin : ℝ} (hvmin : 0 < vmin) : 0 < slopeBound vmin := by
  unfold slopeBound
  positivity

theorem gaussian_slope_bound {vmin : ℝ} (hvmin : 0 < vmin) {v : ℝ≥0}
    (hvl : vmin ≤ v) (hvu : (v : ℝ) ≤ 4) (m r : ℝ) :
    |gaussianSlope m v r| ≤ slopeBound vmin := by
  have hv : 0 < (v : ℝ) := hvmin.trans_le hvl
  have hc : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ (Real.sqrt (2 * Real.pi * vmin))⁻¹ := by
    apply inv_anti₀ (by positivity : 0 < Real.sqrt (2 * Real.pi * vmin))
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hvl (by positivity)
  have hi : (v : ℝ)⁻¹ ≤ vmin⁻¹ := inv_anti₀ hvmin hvl
  have ht : |r - m| * Real.exp (-(r - m) ^ 2 / (2 * (v : ℝ))) ≤ 9 := by
    linarith [gaussian_tail_bound hv (r - m)]
  have he : |gaussianSlope m v r| =
      ((Real.sqrt (2 * Real.pi * v))⁻¹ * (v : ℝ)⁻¹) *
        (|r - m| * Real.exp (-(r - m) ^ 2 / (2 * (v : ℝ)))) := by
    unfold gaussianSlope gaussianPDFReal
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hv,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    ring
  rw [he]
  exact mul_le_mul (mul_le_mul hc hi (by positivity) (by positivity)) ht (by positivity) (by positivity)

theorem gaussian_lipschitz {vmin : ℝ} (hvmin : 0 < vmin) {v : ℝ≥0}
    (hvl : vmin ≤ v) (hvu : (v : ℝ) ≤ 4) (m : ℝ) :
    LipschitzWith ⟨slopeBound vmin, (slopeBound_pos hvmin).le⟩ (gaussianPDFReal m v) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun r => (gaussian_hasDerivAt m v r).differentiableAt)
  intro r
  change ‖deriv (gaussianPDFReal m v) r‖ ≤ slopeBound vmin
  rw [(gaussian_hasDerivAt m v r).deriv, Real.norm_eq_abs]
  exact gaussian_slope_bound hvmin hvl hvu m r

end HotSpots.Detector
