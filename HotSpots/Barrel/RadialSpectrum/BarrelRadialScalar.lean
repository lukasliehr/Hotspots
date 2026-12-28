import HotSpots.Barrel.RadialSpectrum.BarrelProfileTransport
import HotSpots.Barrel.Angular.BarrelAngularL2

/-! The radial scalar map on an actual probability barrel. Angular
averaging and radial change of variables give a contraction whose
restriction to radial functions is an isometry onto all profile L2. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hpos : ∀ x ∈ D, 0 < R x) {w : Space k → ℝ≥0∞} (hw : Measurable w)
  [IsProbabilityMeasure (weightedVolume p D R w)]

local instance radialScalar_sphere_probability : IsProbabilityMeasure (Polar.sphereProbability p) :=
  Polar.sphereProbability_isProbability (NeZero.pos p)

include hp ho hR hw in
theorem weightedPhysical_isProbability : IsProbabilityMeasure (weightedPhysicalMeasure p D R w) := by
  let := MeasureProbability.source_probability (weighted_angularAssembly_preserving hp ho hR hw)
  exact MeasureProbability.probability_left_of_prod _ (Polar.sphereProbability p)

include hp ho hR hw in
theorem physicalProbability_eq : physicalProbability p D R w = weightedPhysicalMeasure p D R w := by
  let := weightedPhysical_isProbability hp ho hR hw
  simp only [physicalProbability, measure_univ, inv_one, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def physicalNormalizationEquiv : Lp E 2 (weightedPhysicalMeasure p D R w) ≃ₗᵢ[ℝ]
    Lp E 2 (physicalProbability p D R w) := by
  let : Nonempty (Space k × Polar.PositiveRadius) := ⟨(0, ⟨1, by norm_num⟩)⟩
  exact MeasureTransport.pullbackEquiv
    (show MeasurePreserving id (physicalProbability p D R w) (weightedPhysicalMeasure p D R w) from
      ⟨measurable_id, by rw [Measure.map_id, physicalProbability_eq hp ho hR hw]⟩)
    MeasurableEmbedding.id

def physicalProfileEquiv : Lp E 2 (weightedPhysicalMeasure p D R w) ≃ₗᵢ[ℝ]
    Lp E 2 ((profileBaseProbability p D R w).prod (beta p)) :=
  (physicalNormalizationEquiv hp ho hR hw).trans (radialProfileEquiv hp ho hR hpos hw)

def radialScalarMap : Lp E 2 (weightedVolume p D R w) →L[ℝ]
    Lp E 2 ((profileBaseProbability p D R w).prod (beta p)) :=
  (physicalProfileEquiv hp ho hR hpos hw).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ProductAverage.averageMap (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)).comp
      (polarEquiv hp ho hR hw).toContinuousLinearEquiv.toContinuousLinearMap)

def radialScalarInverse : Lp E 2 ((profileBaseProbability p D R w).prod (beta p)) →L[ℝ]
    Lp E 2 (weightedVolume p D R w) :=
  (polarEquiv hp ho hR hw).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ProductAverage.liftMap (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)).comp
      (physicalProfileEquiv hp ho hR hpos hw).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem radialScalarMap_norm_le (F : Lp E 2 (weightedVolume p D R w)) :
    ‖radialScalarMap hp ho hR hpos hw F‖ ≤ ‖F‖ := by
  change ‖physicalProfileEquiv hp ho hR hpos hw
    (ProductAverage.averageMap _ _ (polarEquiv hp ho hR hw F))‖ ≤ _
  rw [(physicalProfileEquiv hp ho hR hpos hw).norm_map, ← (polarEquiv hp ho hR hw).norm_map F]
  exact ProductAverage.averageMap_norm_le _ _ _

theorem radialScalarInverse_norm (g : Lp E 2 ((profileBaseProbability p D R w).prod (beta p))) :
    ‖radialScalarInverse hp ho hR hpos hw g‖ = ‖g‖ := by
  change ‖(polarEquiv hp ho hR hw).symm
    (ProductAverage.liftMap _ _ ((physicalProfileEquiv hp ho hR hpos hw).symm g))‖ = _
  rw [(polarEquiv hp ho hR hw).symm.norm_map, ProductAverage.liftMap_norm,
    (physicalProfileEquiv hp ho hR hpos hw).symm.norm_map]

theorem radialScalarMap_inverse (g : Lp E 2 ((profileBaseProbability p D R w).prod (beta p))) :
    radialScalarMap hp ho hR hpos hw (radialScalarInverse hp ho hR hpos hw g) = g := by
  change physicalProfileEquiv hp ho hR hpos hw (ProductAverage.averageMap _ _
    (polarEquiv hp ho hR hw ((polarEquiv hp ho hR hw).symm
      (ProductAverage.liftMap _ _ ((physicalProfileEquiv hp ho hR hpos hw).symm g))))) = g
  rw [(polarEquiv hp ho hR hw).apply_symm_apply, ProductAverage.average_lift,
    (physicalProfileEquiv hp ho hR hpos hw).apply_symm_apply]

theorem radialScalarInverse_map (F : Lp E 2 (weightedVolume p D R w)) :
    radialScalarInverse hp ho hR hpos hw (radialScalarMap hp ho hR hpos hw F) =
      angularProjection hp ho hR hw F := by
  change (polarEquiv hp ho hR hw).symm (ProductAverage.liftMap _ _
    ((physicalProfileEquiv hp ho hR hpos hw).symm
      (physicalProfileEquiv hp ho hR hpos hw (ProductAverage.averageMap _ _ (polarEquiv hp ho hR hw F))))) = _
  rw [(physicalProfileEquiv hp ho hR hpos hw).symm_apply_apply]
  rfl

theorem radialScalarMap_norm_of_radial (F : Lp E 2 (weightedVolume p D R w))
    (hF : angularProjection hp ho hR hw F = F) :
    ‖radialScalarMap hp ho hR hpos hw F‖ = ‖F‖ := by
  rw [← radialScalarInverse_norm hp ho hR hpos hw, radialScalarInverse_map, hF]

end HotSpots.Barrel
