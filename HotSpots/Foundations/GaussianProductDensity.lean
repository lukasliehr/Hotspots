import HotSpots.Foundations.StandardGaussianMoments
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Product densities and the exact density integral for the standard Euclidean Gaussian. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace HotSpots.StandardGaussian

def piDensity (d : ℕ) (x : Fin d → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

theorem piDensity_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ piDensity d x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem piDensity_measurable (d : ℕ) : Measurable (piDensity d) := by
  unfold piDensity
  fun_prop

theorem piDensity_integrable (d : ℕ) : Integrable (piDensity d) volume :=
  Integrable.fintype_prod fun _ : Fin d => integrable_gaussianPDFReal 0 1

theorem pi_probability_density (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
      volume.withDensity (fun x => ENNReal.ofReal (piDensity d x)) := by
  classical
  apply Measure.pi_eq (μ := fun _ : Fin d => gaussianReal 0 1)
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (piDensity_integrable d).restrict
      (Eventually.of_forall (piDensity_nonneg d))]
  change ENNReal.ofReal (∫ x in univ.pi s, piDensity d x) =
    ∏ i : Fin d, gaussianReal 0 1 (s i)
  have hg (i : Fin d) : gaussianReal 0 1 (s i) =
      ENNReal.ofReal (∫ x in s i, gaussianPDFReal 0 1 x) :=
    gaussianReal_apply_eq_integral 0 one_ne_zero (s i)
  simp_rw [hg]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))]
  congr 1
  rw [← integral_indicator (MeasurableSet.univ_pi hs)]
  have he : (univ.pi s).indicator (piDensity d) =
      fun x : Fin d → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    funext x
    by_cases hx : ∀ i, x i ∈ s i
    · rw [indicator_of_mem (by simpa only [mem_univ_pi] using hx)]
      unfold piDensity
      apply Finset.prod_congr rfl
      intro i _
      rw [indicator_of_mem (hx i)]
    · obtain ⟨i, hi⟩ := not_forall.mp hx
      rw [indicator_of_notMem (by simpa only [mem_univ_pi] using (show ¬∀ j, x j ∈ s j from fun h => hi (h i)))]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact indicator_of_notMem hi _
  rw [he, integral_fintype_prod_volume_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact integral_indicator (hs i)

def density (d : ℕ) (x : Space d) : ℝ := piDensity d (WithLp.ofLp x)

theorem density_nonneg (d : ℕ) (x : Space d) : 0 ≤ density d x := piDensity_nonneg d _

theorem integral_density (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space d → E) : (∫ x, F x ∂probability d) = ∫ x, density d x • F x := by
  rw [show probability d = (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)) from map_pi_eq_stdGaussian.symm,
    integral_map_equiv, pi_probability_density]
  rw [integral_withDensity_eq_integral_toReal_smul
    (piDensity_measurable d).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (piDensity d x)).toReal • F (WithLp.toLp 2 x) = _
    rw [ENNReal.toReal_ofReal (piDensity_nonneg d x)]
    rfl

theorem integrable_density_iff (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space d → E) : Integrable F (probability d) ↔
      Integrable (fun x => density d x • F x) volume := by
  rw [show probability d = (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)) from map_pi_eq_stdGaussian.symm,
    integrable_map_equiv, pi_probability_density]
  rw [integrable_withDensity_iff_integrable_smul' (piDensity_measurable d).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (piDensity_nonneg d _)]
  exact (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (g := fun x => density d x • F x) (MeasurableEquiv.toLp 2 _).measurableEmbedding

end HotSpots.StandardGaussian
