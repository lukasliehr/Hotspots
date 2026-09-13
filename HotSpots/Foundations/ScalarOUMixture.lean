import HotSpots.Foundations.EmpiricalOU
import HotSpots.Foundations.DetectorClippedSmooth

/-! Identification of the explicit OU expectation with the detector's actual Gaussian mixture. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal BigOperators
namespace HotSpots.ScalarOU

theorem sample_law {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ScalarGaussian.probability.map (fun r => decay t * x + noise t * r) =
      gaussianReal (decay t * x) (Detector.ouVariance t) := by
  have hh : ScalarGaussian.probability.map (fun r => decay t * x + noise t * r) =
      (ScalarGaussian.probability.map (fun r => noise t * r)).map (fun r => decay t * x + r) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hh, ScalarGaussian.probability, gaussianReal_map_const_mul, gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]
  congr 1
  apply NNReal.eq
  exact (noise_squared ht).trans (Detector.ouVariance_eq ht).symm

theorem value_eq_gaussian {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    value f t x = ∫ r, f r ∂gaussianReal (decay t * x) (Detector.ouVariance t) := by
  rw [← sample_law ht x]
  exact (integral_map (by fun_prop) hf.aestronglyMeasurable).symm

theorem bounded_pdf_integrable {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun r => f r * gaussianPDFReal m v r) := by
  apply ((integrable_gaussianPDFReal m v).const_mul C).mono' (by fun_prop)
  refine Eventually.of_forall fun r => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (hb r) (gaussianPDFReal_nonneg _ _ _)

theorem empirical_eq_mixture {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) {t : ℝ} (ht : 0 < t) (y : Space n) :
    EmpiricalOU.value f t y = ∫ r, f r * Detector.ouMixture t y r := by
  have hv : Detector.ouVariance t ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    rw [Detector.ouVariance_eq ht.le]
    have hh := Real.exp_lt_one_iff.mpr (show -t / 2 < 0 by linarith)
    positivity
  have hi (i : Fin n) := bounded_pdf_integrable hf hb (Detector.ouMeans t y i) (Detector.ouVariance t)
  calc
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ r, f r * gaussianPDFReal (Detector.ouMeans t y i) (Detector.ouVariance t) r := by
      unfold EmpiricalOU.value Empirical.average
      apply congrArg ((n : ℝ)⁻¹ * ·)
      apply Finset.sum_congr rfl
      intro i _
      rw [value_eq_gaussian hf ht.le, integral_gaussianReal_eq_integral_smul hv]
      apply integral_congr_ae
      exact Eventually.of_forall fun r => mul_comm _ _
    _ = ∫ r, (n : ℝ)⁻¹ * ∑ i : Fin n, f r * gaussianPDFReal (Detector.ouMeans t y i) (Detector.ouVariance t) r := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by
        simp only [Detector.ouMixture, Detector.mixture, Finset.mul_sum]
        ring

theorem detector_positive {astar δ : ℝ} (hstar : 0 < astar) (hδ : 0 < δ)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ∈ Icc astar (3 / 4))
    {t : ℝ} (ht : δ ≤ t) (y : Space n) (hy : ‖y‖ ^ 2 = 4 * (n : ℝ)) :
    Detector.mixtureFloor (Detector.varianceLower δ) / 6 ≤
      EmpiricalOU.value (Detector.clipped astar δ hδ α) t y := by
  have hα0 : 0 ≤ α := hstar.le.trans hα.1
  obtain ⟨C, hC, hb⟩ := Detector.clipped_derivative_bounds astar hδ 0
  have hα1 : α ≤ 1 := by linarith [hα.2]
  have hbound (r : ℝ) : |Detector.clipped astar δ hδ α r| ≤ C := by
    simpa only [iteratedDeriv_zero] using hb α ⟨hα0, hα1⟩ r
  rw [empirical_eq_mixture (Detector.clipped_contDiff astar hδ hα0).continuous hbound (hδ.trans_le ht)]
  exact Detector.testFunction_clipped hstar hδ hn ht y hy hα

end HotSpots.ScalarOU
