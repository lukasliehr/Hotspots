import HotSpots.Regularity.DifferenceQuotients.L2LocalDifference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Compact smooth test quotients converge strongly in ambient L2 to their
actual directional derivative. This is the test limit used in the converse. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.L2Translation
variable {d : ℕ} {φ : Space d → ℝ}

theorem smooth_difference_average (hφ : ContDiff ℝ 1 φ) (x v : Space d)
    {h : ℝ} (hh : h ≠ 0) :
    (φ (x + h • v) - φ x) / h =
      ∫ θ in (0 : ℝ)..1, fderiv ℝ φ (x + (θ * h) • v) v := by
  have hd (θ : ℝ) : HasDerivAt (fun s : ℝ => φ (x + (s * h) • v))
      (h * fderiv ℝ φ (x + (θ * h) • v) v) θ := by
    have hl := (((hasDerivAt_id θ).mul_const h).smul_const v).const_add x
    have hi := (hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ hl
    simpa only [Function.comp_def, id_eq, one_mul, map_smul, smul_eq_mul] using! hi
  have hc : Continuous (fun θ : ℝ => h * fderiv ℝ φ (x + (θ * h) • v) v) :=
    continuous_const.mul (((hφ.continuous_fderiv (by norm_num)).comp
      (continuous_const.add ((continuous_id.mul_const h).smul continuous_const))).clm_apply continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun θ _ => hd θ) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at he
  simp only [one_mul, zero_mul, zero_smul, add_zero] at he
  exact (div_eq_iff hh).mpr (by simpa only [mul_comm] using he.symm)

theorem smooth_difference_eq_lineAverage (hφ : ContDiff ℝ 1 φ)
    (f g : Scalar d) (v : Space d) (hf : f =ᵐ[volume] φ)
    (hg : g =ᵐ[volume] (fun x => fderiv ℝ φ x v)) {h : ℝ} (hh : h ≠ 0) :
    difference f v h = lineAverage g v h := by
  have hs := (measurePreserving_add_right volume (h • v)).quasiMeasurePreserving.ae_eq hf
  apply Lp.ext
  filter_upwards [difference_ae f v h, lineAverage_ae g v h, hf, hs,
    line_integral_congr hg v h] with x hd ha hf hs hg
  simp only [Function.comp_def] at hs
  rw [hd, ha, hf, hs, hg]
  exact smooth_difference_average hφ x v hh

theorem smooth_difference_tendsto (hφ : ContDiff ℝ 1 φ)
    (f g : Scalar d) (v : Space d) (hf : f =ᵐ[volume] φ)
    (hg : g =ᵐ[volume] (fun x => fderiv ℝ φ x v)) :
    Tendsto (difference f v) (𝓝[≠] 0) (𝓝 g) := by
  apply ((lineAverage_tendsto_zero g v).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (smooth_difference_eq_lineAverage hφ f g v hf hg hh).symm

end HotSpots.L2Translation
