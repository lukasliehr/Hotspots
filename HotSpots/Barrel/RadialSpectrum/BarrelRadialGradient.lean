import HotSpots.Barrel.RadialSpectrum.BarrelRadialScalar
import HotSpots.Barrel.Angular.BarrelVectorProjection

/-! Bounded base and radial coefficient maps for actual gradient fields.
The exact projected energy is the sum of their profile squared norms. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]

local instance radialGradient_sphere_probability : IsProbabilityMeasure (Polar.sphereProbability p) :=
  Polar.sphereProbability_isProbability (NeZero.pos p)

def physicalRadialAverage :
    Lp (Space (k + p)) 2 ((weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)) →L[ℝ]
      Lp ℝ 2 (weightedPhysicalMeasure p D R w) :=
  ProductGradient.radialAverage (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    (polarDirection k p) (polarDirection_continuous k p).aestronglyMeasurable
    (Eventually.of_forall (polarDirection_norm k p)) k

def radialBaseMap : Lp (Space (k + p)) 2 (weightedVolume p D R w) →L[ℝ]
    Lp (Space k) 2 ((profileBaseProbability p D R w).prod (beta p)) :=
  (physicalProfileEquiv hp ho hR hpos hw).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ProductGradient.baseAverage (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p) k p).comp
      (polarEquiv hp ho hR hw).toContinuousLinearEquiv.toContinuousLinearMap)

def radialComponentMap : Lp (Space (k + p)) 2 (weightedVolume p D R w) →L[ℝ]
    Lp ℝ 2 ((profileBaseProbability p D R w).prod (beta p)) :=
  (physicalProfileEquiv hp ho hR hpos hw).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (physicalRadialAverage.comp (polarEquiv hp ho hR hw).toContinuousLinearEquiv.toContinuousLinearMap)

theorem radialBaseMap_projection (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    radialBaseMap hp ho hR hpos hw (angularVectorProjection hp ho hR hw G) = radialBaseMap hp ho hR hpos hw G := by
  change physicalProfileEquiv hp ho hR hpos hw (ProductGradient.baseAverage _ _ k p
    (polarEquiv hp ho hR hw (angularVectorProjection hp ho hR hw G))) = _
  rw [angularVectorProjection_polar, polarVectorProjection, ProductGradient.baseAverage_projection]
  rfl

theorem radialComponentMap_projection (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    radialComponentMap hp ho hR hpos hw (angularVectorProjection hp ho hR hw G) =
      radialComponentMap hp ho hR hpos hw G := by
  change physicalProfileEquiv hp ho hR hpos hw (physicalRadialAverage
    (polarEquiv hp ho hR hw (angularVectorProjection hp ho hR hw G))) = _
  rw [angularVectorProjection_polar, physicalRadialAverage, polarVectorProjection, ProductGradient.radialAverage_projection]
  rfl

theorem radialGradient_norm_square (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖angularVectorProjection hp ho hR hw G‖ ^ 2 =
      ‖radialBaseMap hp ho hR hpos hw G‖ ^ 2 + ‖radialComponentMap hp ho hR hpos hw G‖ ^ 2 := by
  have hi := ProductGradient.projection_inner (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    (polarDirection k p) (polarDirection_continuous k p).aestronglyMeasurable
    (Eventually.of_forall (polarDirection_norm k p)) k (polarEquiv hp ho hR hw G)
      (polarVectorProjection (polarEquiv hp ho hR hw G))
  simp only [polarVectorProjection, ProductGradient.baseAverage_projection,
    ProductGradient.radialAverage_projection, real_inner_self_eq_norm_sq] at hi
  rw [← (polarEquiv hp ho hR hw).norm_map (angularVectorProjection hp ho hR hw G), angularVectorProjection_polar]
  change ‖polarVectorProjection (polarEquiv hp ho hR hw G)‖ ^ 2 =
    ‖physicalProfileEquiv hp ho hR hpos hw (ProductGradient.baseAverage _ _ k p (polarEquiv hp ho hR hw G))‖ ^ 2 +
    ‖physicalProfileEquiv hp ho hR hpos hw (physicalRadialAverage (polarEquiv hp ho hR hw G))‖ ^ 2
  rw [(physicalProfileEquiv hp ho hR hpos hw).norm_map, (physicalProfileEquiv hp ho hR hpos hw).norm_map]
  exact hi

theorem radialGradient_norm_square_of_fixed (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    (hG : angularVectorProjection hp ho hR hw G = G) :
    ‖G‖ ^ 2 = ‖radialBaseMap hp ho hR hpos hw G‖ ^ 2 + ‖radialComponentMap hp ho hR hpos hw G‖ ^ 2 := by
  rw [← radialGradient_norm_square, hG]

end HotSpots.Barrel
