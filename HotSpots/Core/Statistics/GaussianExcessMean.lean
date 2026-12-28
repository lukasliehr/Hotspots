import HotSpots.Core.Statistics.GaussianStatisticMoments

/-! The baseline Gaussian excess has strictly positive mean, and larger variances increase it. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HotSpots.GaussianStatistics

theorem excess_abs_mono {x y : ℝ} (hxy : |x| ≤ |y|) : Clipping.excess x ≤ Clipping.excess y := by
  unfold Clipping.excess
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hxy 1) le_rfl) 2

theorem excess_scale_mono {c : ℝ} (hc : 1 ≤ c) (x : ℝ) :
    Clipping.excess x ≤ Clipping.excess (c * x) := by
  apply excess_abs_mono
  rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hc)]
  have h := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
  simpa only [one_mul] using h

def baselineExcess : ℝ := ∫ x : ℝ, Clipping.excess x ∂gaussianReal 0 (1 / 2 : ℝ≥0)

theorem baselineExcess_pos : 0 < baselineExcess := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hi := (integrable_density_iff hv Clipping.excess).mp
    (excess_integrable (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num))
  have hc : Continuous (fun x : ℝ => gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * Clipping.excess x) := by
    have he := Clipping.excess_contDiff.continuous
    unfold gaussianPDFReal
    fun_prop
  have hn : 0 ≤ (fun x : ℝ => gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * Clipping.excess x) :=
    fun x => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Clipping.excess_nonneg x)
  have hp : gaussianPDFReal 0 (1 / 2 : ℝ≥0) 2 * Clipping.excess 2 ≠ 0 := by
    have h := gaussianPDFReal_pos 0 (1 / 2 : ℝ≥0) 2 hv
    norm_num [Clipping.excess] at ⊢
    exact h.ne'
  unfold baselineExcess
  rw [integral_gaussianReal_eq_integral_smul hv]
  exact integral_pos_of_integrable_nonneg_nonzero hc hi hn hp

theorem scaled_baseline_law (v : ℝ≥0) :
    (gaussianReal 0 (1 / 2 : ℝ≥0)).map (fun x : ℝ => Real.sqrt (2 * (v : ℝ)) * x) =
      gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem excess_mean_ge_baseline {v : ℝ≥0} (hv₀ : (1 / 2 : ℝ≥0) ≤ v) (hv₁ : v ≤ 1) :
    baselineExcess ≤ ∫ x : ℝ, Clipping.excess x ∂gaussianReal 0 v := by
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) hv₀
  have hs : 1 ≤ Real.sqrt (2 * (v : ℝ)) := by
    have hvR : (1 / 2 : ℝ) ≤ v := by exact_mod_cast hv₀
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * (v : ℝ)), Real.sqrt_nonneg (2 * (v : ℝ))]
  have hi : Integrable Clipping.excess
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).map (fun x : ℝ => Real.sqrt (2 * (v : ℝ)) * x)) := by
    rw [scaled_baseline_law]
    exact excess_integrable hv hv₁
  have hm : Measurable (fun x : ℝ => Real.sqrt (2 * (v : ℝ)) * x) := by fun_prop
  have he := integral_map hm.aemeasurable hi.aestronglyMeasurable
  rw [scaled_baseline_law] at he
  rw [he]
  exact integral_mono (excess_integrable (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num))
    (hi.comp_aemeasurable hm.aemeasurable) (fun x => excess_scale_mono hs x)

end HotSpots.GaussianStatistics
