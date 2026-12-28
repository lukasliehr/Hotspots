import HotSpots.Barrel.Angular.BarrelAngularFormula

/-! Angular representatives respect almost-everywhere equality by Fubini. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {k p : ℕ} (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) {w : Space k → ℝ≥0∞} (hw : Measurable w)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
include hp ho hR hw in
theorem angularIntegral_congr {f g : Space (k + p) → E}
    (hfg : f =ᵐ[weightedVolume p D R w] g) :
    angularIntegral f =ᵐ[weightedVolume p D R w] angularIntegral g := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  have h := ProductAverage.average_congr (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    ((weighted_angularAssembly_preserving hp ho hR hw).quasiMeasurePreserving.ae_eq hfg)
  have hl := (measurePreserving_fst (μ := weightedPhysicalMeasure p D R w)
    (ν := Polar.sphereProbability p)).quasiMeasurePreserving.ae_eq h
  rw [← (weighted_angularAssembly_preserving hp ho hR hw).map_eq]
  apply (angularAssembly_measurableEmbedding k p).ae_map_iff.mpr
  filter_upwards [hl] with q hq
  simp only [angularIntegral_assembly]
  exact hq

theorem angularProjection_of_representative [NeZero p]
    (F : Lp E 2 (weightedVolume p D R w)) {f : Space (k + p) → E}
    (hF : F =ᵐ[weightedVolume p D R w] f) :
    angularProjection hp ho hR hw F =ᵐ[weightedVolume p D R w] angularIntegral f :=
  (angularProjection_ae hp ho hR hw F).trans (angularIntegral_congr hp ho hR hw hF)

end HotSpots.Barrel
