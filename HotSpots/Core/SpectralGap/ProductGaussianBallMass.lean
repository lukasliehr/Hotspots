import HotSpots.Core.SpectralGap.ProductGaussian
import Mathlib.Probability.ConditionalProbability

/-! The exact second moment and a uniform lower bound on the conditioning probability. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal BigOperators

namespace HotSpots.ProductGaussian

theorem coordinate_square_integrable (n : ℕ) (v : ℝ≥0) (i : Fin n) :
    Integrable (fun y : Space n => (y i) ^ 2) (probability n v) := by
  have hi : Integrable (fun r : ℝ => r ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  exact (show MeasurePreserving (fun y : Space n => y i) (probability n v) (gaussianReal 0 v) from
    ⟨coordinate_measurable n i, coordinate_law n v i⟩).integrable_comp_of_integrable hi

theorem coordinate_square_mean (n : ℕ) (v : ℝ≥0) (i : Fin n) :
    (∫ y : Space n, (y i) ^ 2 ∂probability n v) = v := by
  have he := integral_map (coordinate_measurable n i).aemeasurable
    (show AEStronglyMeasurable (fun r : ℝ => r ^ 2)
      ((probability n v).map (fun y : Space n => y i)) from (by fun_prop))
  rw [coordinate_law, CoreMass.gaussian_square_mean] at he
  exact he.symm

theorem norm_square_integrable (n : ℕ) (v : ℝ≥0) :
    Integrable (fun y : Space n => ‖y‖ ^ 2) (probability n v) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ (fun i _ => coordinate_square_integrable n v i)

theorem norm_square_mean (n : ℕ) (v : ℝ≥0) :
    (∫ y : Space n, ‖y‖ ^ 2 ∂probability n v) = (n : ℝ) * v := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => coordinate_square_integrable n v i)]
  simp only [coordinate_square_mean, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem core_radius_pos {n : ℕ} (hn : 0 < n) : 0 < 2 * Real.sqrt (n : ℝ) := by
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast hn))

theorem core_ball_mass {n : ℕ} (hn : 0 < n) :
    (7 / 8 : ℝ) ≤ (probability n (1 / 2)).real (ball (0 : Space n) (2 * Real.sqrt n)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun y : Space n => sq_nonneg ‖y‖)
    (norm_square_integrable n (1 / 2)) (4 * (n : ℝ))
  rw [norm_square_mean] at hm
  have ht : (probability n (1 / 2)).real {y : Space n | 4 * (n : ℝ) ≤ ‖y‖ ^ 2} ≤ 1 / 8 := by
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hm
    nlinarith
  have hu : ball (0 : Space n) (2 * Real.sqrt n) ∪
      {y : Space n | 4 * (n : ℝ) ≤ ‖y‖ ^ 2} = univ := by
    ext y
    simp only [mem_union, mem_ball, dist_zero_right, mem_ofPred_eq, mem_univ, iff_true]
    by_cases hy : ‖y‖ < 2 * Real.sqrt n
    · exact Or.inl hy
    · right
      have hnorm := le_of_not_gt hy
      nlinarith [Real.sq_sqrt hnR.le, Real.sqrt_nonneg (n : ℝ), norm_nonneg y]
  have h := measureReal_union_le (μ := probability n (1 / 2))
    (ball (0 : Space n) (2 * Real.sqrt n)) {y : Space n | 4 * (n : ℝ) ≤ ‖y‖ ^ 2}
  rw [hu] at h
  have hmass : (probability n (1 / 2)).real univ = 1 := by simp
  rw [hmass] at h
  linarith

end HotSpots.ProductGaussian

namespace HotSpots.CoreMass

theorem conditional_event_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Set Ω} (hB : MeasurableSet B) (hm : (7 / 8 : ℝ) ≤ μ.real B)
    (E : Set Ω) : (cond μ B).real E ≤ (8 / 7 : ℝ) * μ.real E := by
  have hp : 0 < μ.real B := by linarith
  have hi : (μ.real B)⁻¹ ≤ (8 / 7 : ℝ) := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 8) hm
    norm_num at h
    exact h
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    measureReal_restrict_apply' hB]
  exact mul_le_mul hi (measureReal_mono inter_subset_left) (measureReal_nonneg) (by norm_num)

end HotSpots.CoreMass
