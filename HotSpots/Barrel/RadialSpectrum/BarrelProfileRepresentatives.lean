import HotSpots.Barrel.RadialSpectrum.BarrelRadialScalar
import HotSpots.Barrel.RadialSpectrum.LpEmbeddingRepresentatives

/-! Almost-everywhere formulas for the radial isometry use the actual
measure-preserving maps and whole-sphere representatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

theorem profileBaseProbability_ae_base {k : ℕ} (p : ℕ) {D : Set (Space k)}
    (hD : MeasurableSet D) (R : Space k → ℝ) (w : Space k → ℝ≥0∞) :
    ∀ᵐ x ∂profileBaseProbability p D R w, x ∈ D := by
  unfold profileBaseProbability profileBaseMeasure
  exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hD)) _

theorem beta_ae_unit {p : ℕ} (hp : 0 < p) : ∀ᵐ s ∂beta p, s ∈ Ioo (0 : ℝ) 1 := by
  rw [beta_density hp]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem profileProbability_ae_region {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    (hD : MeasurableSet D) (R : Space k → ℝ) (w : Space k → ℝ≥0∞) :
    ∀ᵐ q ∂(profileBaseProbability p D R w).prod (beta p), q.1 ∈ D ∧ q.2 ∈ Ioo (0 : ℝ) 1 := by
  let : NeZero p := ⟨hp.ne'⟩
  exact ((Measure.quasiMeasurePreserving_fst (μ := profileBaseProbability p D R w) (ν := beta p)).ae
    (profileBaseProbability_ae_base p hD R w)).and
      ((Measure.quasiMeasurePreserving_snd (μ := profileBaseProbability p D R w) (ν := beta p)).ae
        (beta_ae_unit hp))

variable {k p : ℕ} (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem radialProfileEquiv_of_representative (F : Lp E 2 (physicalProbability p D R w))
    {g : Space k × ℝ → E} (hF : F =ᵐ[physicalProbability p D R w] g ∘ physicalValue) :
    radialProfileEquiv hp ho hR hpos hw F =ᵐ[(profileBaseProbability p D R w).prod (beta p)]
      (fun q => g (q.1, R q.1 * q.2)) := by
  let : Nonempty (Space k × Polar.PositiveRadius) := ⟨(0, ⟨1, by norm_num⟩)⟩
  have hi := MeasureTransport.pullbackEquiv_symm_of_representative
    (physicalValue_interior_preserving ho hR hw) (physicalValue_embedding k) F hF
  have hs := MeasureTransport.pullbackEquiv_of_representative
    (profileScale_interior_preserving hp ho hR hpos hw)
    (MeasureTransport.fiberScaleEquiv (interiorRadius_measurable ho hR)
      (fun x => (interiorRadius_pos hpos x).ne')).measurableEmbedding _ hi
  change radialProfileEquiv hp ho hR hpos hw F =ᵐ[(profileBaseProbability p D R w).prod (beta p)]
    (g ∘ MeasureTransport.fiberScale (interiorRadius D R)) at hs
  filter_upwards [hs, profileProbability_ae_region hp ho.measurableSet R w] with q hq hreg
  rw [hq]
  simp only [Function.comp_def, MeasureTransport.fiberScale, interiorRadius_eq hreg.1]

theorem radialProfileEquiv_integral (F : Lp E 2 (physicalProbability p D R w)) :
    (∫ q, radialProfileEquiv hp ho hR hpos hw F q ∂(profileBaseProbability p D R w).prod (beta p)) =
      ∫ q, F q ∂physicalProbability p D R w := by
  let : Nonempty (Space k × Polar.PositiveRadius) := ⟨(0, ⟨1, by norm_num⟩)⟩
  exact (MeasureTransport.pullbackEquiv_integral (profileScale_interior_preserving hp ho hR hpos hw)
    (MeasureTransport.fiberScaleEquiv (interiorRadius_measurable ho hR)
      (fun x => (interiorRadius_pos hpos x).ne')).measurableEmbedding _).trans
    (MeasureTransport.pullbackEquiv_symm_integral (physicalValue_interior_preserving ho hR hw)
      (physicalValue_embedding k) F)

end General

variable [NeZero p] [IsProbabilityMeasure (weightedVolume p D R w)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem physicalNormalizationEquiv_ae (F : Lp E 2 (weightedPhysicalMeasure p D R w)) :
    physicalNormalizationEquiv hp ho hR hw F =ᵐ[physicalProbability p D R w] F := by
  let : Nonempty (Space k × Polar.PositiveRadius) := ⟨(0, ⟨1, by norm_num⟩)⟩
  exact Lp.coeFn_compMeasurePreserving F
    (show MeasurePreserving id (physicalProbability p D R w) (weightedPhysicalMeasure p D R w) from
      ⟨measurable_id, by rw [Measure.map_id, physicalProbability_eq hp ho hR hw]⟩)

theorem physicalProfileEquiv_of_representative (F : Lp E 2 (weightedPhysicalMeasure p D R w))
    {g : Space k × ℝ → E} (hF : F =ᵐ[weightedPhysicalMeasure p D R w] g ∘ physicalValue) :
    physicalProfileEquiv hp ho hR hpos hw F =ᵐ[(profileBaseProbability p D R w).prod (beta p)]
      (fun q => g (q.1, R q.1 * q.2)) := by
  apply radialProfileEquiv_of_representative hp ho hR hpos hw
  exact (physicalNormalizationEquiv_ae hp ho hR hw F).trans (Measure.ae_smul_measure hF _)

theorem physicalProfileEquiv_integral (F : Lp E 2 (weightedPhysicalMeasure p D R w)) :
    (∫ q, physicalProfileEquiv hp ho hR hpos hw F q ∂(profileBaseProbability p D R w).prod (beta p)) =
      ∫ q, F q ∂weightedPhysicalMeasure p D R w := by
  change (∫ q, radialProfileEquiv hp ho hR hpos hw (physicalNormalizationEquiv hp ho hR hw F) q
    ∂(profileBaseProbability p D R w).prod (beta p)) = _
  rw [radialProfileEquiv_integral, integral_congr_ae (physicalNormalizationEquiv_ae hp ho hR hw F),
    physicalProbability_eq hp ho hR hw]

end HotSpots.Barrel
