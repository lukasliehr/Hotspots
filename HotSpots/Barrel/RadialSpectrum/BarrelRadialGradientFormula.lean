import HotSpots.Barrel.RadialSpectrum.BarrelRadialGradient
import HotSpots.Barrel.RadialSpectrum.BarrelProfileRepresentatives
import HotSpots.Barrel.RadialSpectrum.BarrelPhysicalMeanDerivative

/-! The two bounded gradient coefficient maps agree almost everywhere
with the actual base and radial derivatives of each smooth profile. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]

local instance radialGradientFormula_sphere_probability : IsProbabilityMeasure (Polar.sphereProbability p) :=
  Polar.sphereProbability_isProbability (NeZero.pos p)

theorem radialBaseMap_gradient_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    {f : Space (k + p) → ℝ} (hG : G =ᵐ[weightedVolume p D R w] gradient f) :
    radialBaseMap hp ho hR hpos hw G =ᵐ[(profileBaseProbability p D R w).prod (beta p)]
      (fun q => physicalBase f (q.1, R q.1 * q.2)) := by
  apply physicalProfileEquiv_of_representative hp ho hR hpos hw
  have hpol := (polarEquiv_ae hp ho hR hw G).trans
    ((weighted_angularAssembly_preserving hp ho hR hw).quasiMeasurePreserving.ae_eq hG)
  have ha := (ProductGradient.baseAverage_ae (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    (polarEquiv hp ho hR hw G)).trans
      (ProductAverage.average_congr (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
        (hpol.mono fun q hq => congrArg (baseMap k p) hq))
  filter_upwards [ha] with q hq
  refine hq.trans ?_
  simp only [physicalBase, Function.comp_def, physicalValue, ProductAverage.average, slicePoint_assembly]

theorem radialComponentMap_gradient_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    {f : Space (k + p) → ℝ} (hG : G =ᵐ[weightedVolume p D R w] gradient f) :
    radialComponentMap hp ho hR hpos hw G =ᵐ[(profileBaseProbability p D R w).prod (beta p)]
      (fun q => physicalRadial f (q.1, R q.1 * q.2)) := by
  apply physicalProfileEquiv_of_representative hp ho hR hpos hw
  have hpol := (polarEquiv_ae hp ho hR hw G).trans
    ((weighted_angularAssembly_preserving hp ho hR hw).quasiMeasurePreserving.ae_eq hG)
  have ha := (ProductGradient.radialAverage_ae (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    (polarDirection k p) (polarDirection_continuous k p).aestronglyMeasurable
    (Eventually.of_forall (polarDirection_norm k p)) (polarEquiv hp ho hR hw G)).trans
      (ProductAverage.average_congr (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
        (hpol.mono fun q hq => congrArg (fun v => inner ℝ (polarDirection k p q) (fiberMap k p v)) hq))
  filter_upwards [ha] with q hq
  refine hq.trans ?_
  simp only [physicalRadial, Function.comp_def, physicalValue, ProductAverage.average, slicePoint_assembly, polarDirection]
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => real_inner_comm _ _

end HotSpots.Barrel
