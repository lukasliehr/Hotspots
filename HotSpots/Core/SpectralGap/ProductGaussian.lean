import HotSpots.Core.SpectralGap.GaussianEmpiricalConcentration
import HotSpots.Gaussian.GaussianPolar

/-! The finite product Gaussian transported to the original Euclidean space. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace HotSpots.ProductGaussian

def probability (n : ℕ) (v : ℝ≥0) : Measure (Space n) :=
  (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))

instance probability_isProbability (n : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (probability n v) :=
  Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable

theorem coordinate_measurable (n : ℕ) (i : Fin n) : Measurable (fun y : Space n => y i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).measurable

theorem coordinate_law (n : ℕ) (v : ℝ≥0) (i : Fin n) :
    (probability n v).map (fun y : Space n => y i) = gaussianReal 0 v := by
  rw [probability, Measure.map_map (coordinate_measurable n i)
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable]
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v) i).map_eq

theorem independent (n : ℕ) (v : ℝ≥0) :
    iIndepFun (fun i (y : Space n) => y i) (probability n v) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (coordinate_measurable n i).aemeasurable)]
  simp_rw [coordinate_law]
  rw [probability, Measure.map_map (measurable_pi_lambda _ (coordinate_measurable n))
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable]
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map id = _
  rw [Measure.map_id]

def piDensity (n : ℕ) (v : ℝ≥0) (x : Fin n → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 v (x i)

theorem piDensity_nonneg (n : ℕ) (v : ℝ≥0) (x : Fin n → ℝ) : 0 ≤ piDensity n v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem piDensity_integrable (n : ℕ) (v : ℝ≥0) : Integrable (piDensity n v) volume :=
  Integrable.fintype_prod fun _ : Fin n => integrable_gaussianPDFReal 0 v

theorem pi_probability_density (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 v) =
      volume.withDensity (fun x => ENNReal.ofReal (piDensity n v x)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (piDensity_integrable n v).restrict
      (Filter.Eventually.of_forall (piDensity_nonneg n v))]
  change ENNReal.ofReal (∫ x in univ.pi s, piDensity n v x) = ∏ i, gaussianReal 0 v (s i)
  have hg (i : Fin n) : gaussianReal 0 v (s i) =
      ENNReal.ofReal (∫ x in s i, gaussianPDFReal 0 v x) := gaussianReal_apply_eq_integral 0 hv (s i)
  simp_rw [hg]
  rw [← ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (fun x => gaussianPDFReal_nonneg 0 v x))]
  congr 1
  rw [← integral_indicator (MeasurableSet.univ_pi hs)]
  have he : (univ.pi s).indicator (piDensity n v) =
      fun x : Fin n → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 v) (x i) := by
    funext x
    by_cases hx : ∀ i, x i ∈ s i
    · rw [indicator_of_mem (by simpa only [mem_univ_pi] using hx)]
      unfold piDensity
      apply Finset.prod_congr rfl
      intro i _
      rw [indicator_of_mem (hx i)]
    · obtain ⟨i, hi⟩ := not_forall.mp hx
      rw [indicator_of_notMem (by simpa only [mem_univ_pi] using
        (show ¬∀ j, x j ∈ s j from fun h => hi (h i)))]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact indicator_of_notMem hi _
  rw [he, integral_fintype_prod_volume_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact integral_indicator (hs i)

def density (n : ℕ) (v : ℝ≥0) (y : Space n) : ℝ := piDensity n v (WithLp.ofLp y)

theorem density_continuous (n : ℕ) (v : ℝ≥0) : Continuous (density n v) := by
  unfold density piDensity gaussianPDFReal
  fun_prop

theorem probability_eq_density (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    probability n v = volume.withDensity (fun y => ENNReal.ofReal (density n v y)) := by
  have ht := MeasureTransport.withDensity_map (PiLp.volume_preserving_toLp (Fin n))
    (density_continuous n v).measurable.ennreal_ofReal
  change MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → Space n)
    (volume.withDensity (fun x => ENNReal.ofReal (piDensity n v x)))
    (volume.withDensity (fun x => ENNReal.ofReal (density n v x))) at ht
  rw [← pi_probability_density n hv] at ht
  exact ht.map_eq

theorem density_half (n : ℕ) (y : Space n) :
    density n (1 / 2) y = ((Real.sqrt Real.pi)⁻¹) ^ n * Real.exp (-‖y‖ ^ 2) := by
  unfold density piDensity gaussianPDFReal
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
  have he : (2 : ℝ) * Real.pi * (1 / 2) = Real.pi := by ring
  simp_rw [he]
  norm_num only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]

end HotSpots.ProductGaussian
