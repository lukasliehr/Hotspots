import HotSpots.Barrel.RadialSpectrum.BarrelProfileRepresentatives
import HotSpots.Barrel.RadialSpectrum.BarrelPhysicalMean

/-! The radial scalar map has the whole-sphere profile representative,
preserves means, and has the exact squared-norm identity on radial classes. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local instance radialFormula_sphere_probability : IsProbabilityMeasure (Polar.sphereProbability p) :=
  Polar.sphereProbability_isProbability (NeZero.pos p)

theorem radialScalarMap_of_representative (F : Lp E 2 (weightedVolume p D R w))
    {f : Space (k + p) → E} (hF : F =ᵐ[weightedVolume p D R w] f) :
    radialScalarMap hp ho hR hpos hw F =ᵐ[(profileBaseProbability p D R w).prod (beta p)] smoothProfile f R := by
  apply physicalProfileEquiv_of_representative hp ho hR hpos hw
  have hpol := (polarEquiv_ae hp ho hR hw F).trans
    ((weighted_angularAssembly_preserving hp ho hR hw).quasiMeasurePreserving.ae_eq hF)
  have ha := (ProductAverage.averageMap_ae (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    (polarEquiv hp ho hR hw F)).trans
      (ProductAverage.average_congr (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p) hpol)
  filter_upwards [ha] with q hq
  refine hq.trans ?_
  simp only [physicalMean, Function.comp_def, physicalValue, ProductAverage.average, slicePoint_assembly]

theorem radialScalarMap_integral (F : Lp E 2 (weightedVolume p D R w)) :
    (∫ q, radialScalarMap hp ho hR hpos hw F q ∂(profileBaseProbability p D R w).prod (beta p)) =
      ∫ z, F z ∂weightedVolume p D R w := by
  let := weightedPhysical_isProbability hp ho hR hw
  change (∫ q, physicalProfileEquiv hp ho hR hpos hw
    (ProductAverage.averageMap _ _ (polarEquiv hp ho hR hw F)) q
      ∂(profileBaseProbability p D R w).prod (beta p)) = _
  rw [physicalProfileEquiv_integral,
    integral_congr_ae (ProductAverage.averageMap_ae _ _ (polarEquiv hp ho hR hw F))]
  change (∫ q, ∫ θ, polarEquiv hp ho hR hw F (q, θ) ∂Polar.sphereProbability p
    ∂weightedPhysicalMeasure p D R w) = _
  rw [← integral_prod _ ((Lp.memLp (polarEquiv hp ho hR hw F)).integrable (by norm_num)),
    integral_congr_ae (polarEquiv_ae hp ho hR hw F)]
  exact (weighted_angularAssembly_preserving hp ho hR hw).integral_comp
    (angularAssembly_measurableEmbedding k p) F

theorem radialScalarMap_norm_square (F : Lp E 2 (weightedVolume p D R w))
    (hF : angularProjection hp ho hR hw F = F) :
    ‖F‖ ^ 2 = ∫ q, ‖radialScalarMap hp ho hR hpos hw F q‖ ^ 2
      ∂(profileBaseProbability p D R w).prod (beta p) := by
  rw [← BoundedWeight.l2_norm_sq_integral, radialScalarMap_norm_of_radial hp ho hR hpos hw F hF]

end HotSpots.Barrel
