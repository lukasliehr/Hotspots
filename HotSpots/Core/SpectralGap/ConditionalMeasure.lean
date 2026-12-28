import HotSpots.Core.SpectralGap.ConditionalProbabilityWeights
import HotSpots.Sobolev.Approximation.L2Averaging

/-! Each actual finite conditional density defines a probability measure.
Its Lp classes agree with those of the interval volume, and Jensen's
inequality controls scalar and vector conditional averages. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.ConditionalKernel

def conditionalMeasure {A : ℝ} (_hA : 0 < A) (ε a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 A)).withDensity (fun x => ENNReal.ofReal (rho A ε a x))

theorem rho_integrable {A : ℝ} (hA : 0 < A) (ε a : ℝ) :
    Integrable (rho A ε a) (volume.restrict (Ioo 0 A)) :=
  (rho_continuous hA ε a).integrableOn_Icc.mono_set Ioo_subset_Icc_self

instance conditionalMeasure_isProbability {A : ℝ} (hA : 0 < A) (ε a : ℝ) :
    IsProbabilityMeasure (conditionalMeasure hA ε a) where
  measure_univ := by
    rw [conditionalMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (rho_integrable hA ε a)
        (Eventually.of_forall (fun x => (rho_pos hA ε a x).le)),
      rho_integral hA, ENNReal.ofReal_one]

theorem conditionalMeasure_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ} (hA : 0 < A) (ε a : ℝ) (f : ℝ → E) :
    (∫ x, f x ∂conditionalMeasure hA ε a) = average A ε a f := by
  have hm := (rho_integrable hA ε a).aestronglyMeasurable.aemeasurable.real_toNNReal
  change (∫ x, f x ∂(volume.restrict (Ioo 0 A)).withDensity
    (fun x => (Real.toNNReal (rho A ε a x) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul₀ hm]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (Real.toNNReal (rho A ε a x) : ℝ) • f x = rho A ε a x • f x
    rw [Real.coe_toNNReal _ (rho_pos hA ε a x).le]

theorem conditionalMeasure_memLp_iff {E : Type*} [NormedAddCommGroup E]
    {A : ℝ} (hA : 0 < A) (ε a : ℝ) (f : ℝ → E) (p : ℝ≥0∞) :
    MemLp f p (conditionalMeasure hA ε a) ↔ MemLp f p (volume.restrict (Ioo 0 A)) := by
  obtain ⟨m, M, hm, hbounds⟩ := Interval.continuous_weight_bounds hA
    (rho_continuous hA ε a).continuousOn (fun x _ => rho_pos hA ε a x)
  have hlo : ∀ᵐ x ∂volume.restrict (Ioo 0 A), (m : ℝ) ≤ rho A ε a x :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun x hx => (hbounds x (Ioo_subset_Icc_self hx)).1)
  have hhi : ∀ᵐ x ∂volume.restrict (Ioo 0 A), rho A ε a x ≤ (M : ℝ) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun x hx => (hbounds x (Ioo_subset_Icc_self hx)).2)
  let W := BoundedWeight.ofReal (rho A ε a) (rho_integrable hA ε a).aestronglyMeasurable.aemeasurable
    (show 0 < (m : ℝ) from hm) hlo hhi
  have he : W.measure = conditionalMeasure hA ε a := rfl
  rw [← he]
  exact W.memLp_iff

theorem average_jensen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) :
    ‖average A ε a f‖ ^ 2 ≤ average A ε a (fun x => ‖f x‖ ^ 2) := by
  have h := L2Translation.norm_integral_sq_le ((conditionalMeasure_memLp_iff hA ε a f 2).mpr hf)
  simpa only [conditionalMeasure_integral hA] using h

end HotSpots.ConditionalKernel
