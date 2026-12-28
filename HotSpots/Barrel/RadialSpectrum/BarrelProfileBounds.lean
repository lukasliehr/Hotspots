import HotSpots.Barrel.RadialSpectrum.BarrelProfileDerivativeMaps

/-! Explicit weighted L2 bounds for differences of the two derivative
profiles. The constants are the radius and its Lipschitz constant. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]
  {a C : ℝ≥0} (hLip : LipschitzOnWith a R D) (hbound : ∀ x ∈ D, R x ≤ C)

theorem profileSlopeMultiplier_norm_le (b : Lp ℝ 2 ((profileBaseProbability p D R w).prod (beta p))) :
    ‖profileSlopeMultiplier hp ho hLip b‖ ≤ (a : ℝ) * ‖b‖ :=
  L2VectorMultiplier.map_norm_le (profileSlope R) profileSlope_measurable.aestronglyMeasurable
    a.coe_nonneg (profileSlope_bound hp ho hLip) b

theorem profileRadiusMultiplier_norm_le (b : Lp ℝ 2 ((profileBaseProbability p D R w).prod (beta p))) :
    ‖profileRadiusMultiplier hp ho hR hpos hbound b‖ ≤ (C : ℝ) * ‖b‖ := by
  unfold profileRadiusMultiplier
  exact L2VectorMultiplier.map_norm_le (μ := (profileBaseProbability p D R w).prod (beta p))
    (E := ℝ) (fun q : Space k × ℝ => interiorRadius D R q.1)
    ((interiorRadius_measurable ho hR).comp measurable_fst).aestronglyMeasurable
    C.coe_nonneg (profileRadius_bound hp ho hpos hbound) b

theorem profileAMap_norm_sq_le (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖profileAMap hp ho hR hpos hw hLip G‖ ^ 2 ≤
      2 * ‖radialBaseMap hp ho hR hpos hw G‖ ^ 2 +
      2 * (a : ℝ) ^ 2 * ‖radialComponentMap hp ho hR hpos hw G‖ ^ 2 := by
  have ht : ‖profileAMap hp ho hR hpos hw hLip G‖ ≤
      ‖radialBaseMap hp ho hR hpos hw G‖ + (a : ℝ) * ‖radialComponentMap hp ho hR hpos hw G‖ :=
    (norm_add_le _ _).trans (add_le_add_right
      (profileSlopeMultiplier_norm_le hp ho hLip (radialComponentMap hp ho hR hpos hw G)) _)
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖radialBaseMap hp ho hR hpos hw G‖ -
    (a : ℝ) * ‖radialComponentMap hp ho hR hpos hw G‖)]

theorem profileBMap_norm_sq_le (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖profileBMap hp ho hR hpos hw hbound G‖ ^ 2 ≤
      (C : ℝ) ^ 2 * ‖radialComponentMap hp ho hR hpos hw G‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (profileRadiusMultiplier_norm_le hp ho hR hpos hbound
    (radialComponentMap hp ho hR hpos hw G)) 2
  simpa only [profileBMap, ContinuousLinearMap.comp_apply, mul_pow] using h

theorem profileAMap_difference_bound (G H : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖profileAMap hp ho hR hpos hw hLip G - profileAMap hp ho hR hpos hw hLip H‖ ^ 2 ≤
      2 * ‖radialBaseMap hp ho hR hpos hw G - radialBaseMap hp ho hR hpos hw H‖ ^ 2 +
      2 * (a : ℝ) ^ 2 * ‖radialComponentMap hp ho hR hpos hw G - radialComponentMap hp ho hR hpos hw H‖ ^ 2 := by
  simpa only [map_sub] using profileAMap_norm_sq_le hp ho hR hpos hw hLip (G - H)

theorem profileBMap_difference_bound (G H : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖profileBMap hp ho hR hpos hw hbound G - profileBMap hp ho hR hpos hw hbound H‖ ^ 2 ≤
      (C : ℝ) ^ 2 * ‖radialComponentMap hp ho hR hpos hw G - radialComponentMap hp ho hR hpos hw H‖ ^ 2 := by
  simpa only [map_sub] using profileBMap_norm_sq_le hp ho hR hpos hw hbound (G - H)

end HotSpots.Barrel
