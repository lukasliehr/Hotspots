import HotSpots.Barrel.RadialSpectrum.BarrelRadialGradientFormula
import HotSpots.Barrel.RadialSpectrum.BarrelProfileChainRule
import HotSpots.Sobolev.Approximation.LipschitzWeakGradient

/-! The chain-rule coefficients define bounded operators on actual L2
gradient fields. Thus both profile derivatives pass to Sobolev limits. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]
  {a C : ℝ≥0} (hLip : LipschitzOnWith a R D) (hbound : ∀ x ∈ D, R x ≤ C)

def profileSlope (R : Space k → ℝ) (q : Space k × ℝ) : Space k := q.2 • gradient R q.1

theorem profileSlope_measurable : Measurable (profileSlope R) :=
  measurable_snd.smul ((LipschitzAnalysis.measurable_gradient R).comp measurable_fst)

include hp ho hLip in
theorem profileSlope_bound : ∀ᵐ q ∂(profileBaseProbability p D R w).prod (beta p),
    ‖profileSlope R q‖ ≤ (a : ℝ) := by
  filter_upwards [profileProbability_ae_region hp ho.measurableSet R w] with q hq
  rw [profileSlope, norm_smul, Real.norm_eq_abs, abs_of_pos hq.2.1]
  calc
    q.2 * ‖gradient R q.1‖ ≤ 1 * ‖gradient R q.1‖ :=
      mul_le_mul_of_nonneg_right hq.2.2.le (norm_nonneg _)
    _ ≤ (a : ℝ) := by simpa using LipschitzAnalysis.norm_gradient_le_on ho hLip hq.1

include hp ho hpos hbound in
theorem profileRadius_bound : ∀ᵐ q ∂(profileBaseProbability p D R w).prod (beta p),
    ‖interiorRadius D R q.1‖ ≤ (C : ℝ) := by
  filter_upwards [profileProbability_ae_region hp ho.measurableSet R w] with q hq
  rw [interiorRadius_eq hq.1, Real.norm_eq_abs, abs_of_pos (hpos _ hq.1)]
  exact hbound _ hq.1

def profileSlopeMultiplier : Lp ℝ 2 ((profileBaseProbability p D R w).prod (beta p)) →L[ℝ]
    Lp (Space k) 2 ((profileBaseProbability p D R w).prod (beta p)) :=
  L2VectorMultiplier.map (profileSlope R) profileSlope_measurable.aestronglyMeasurable
    a.coe_nonneg (profileSlope_bound hp ho hLip)

def profileRadiusMultiplier : Lp ℝ 2 ((profileBaseProbability p D R w).prod (beta p)) →L[ℝ]
    Lp ℝ 2 ((profileBaseProbability p D R w).prod (beta p)) :=
  L2VectorMultiplier.map (fun q => interiorRadius D R q.1)
    ((interiorRadius_measurable ho hR).comp measurable_fst).aestronglyMeasurable
    C.coe_nonneg (profileRadius_bound hp ho hpos hbound)

def profileAMap : Lp (Space (k + p)) 2 (weightedVolume p D R w) →L[ℝ]
    Lp (Space k) 2 ((profileBaseProbability p D R w).prod (beta p)) :=
  radialBaseMap hp ho hR hpos hw +
    (profileSlopeMultiplier hp ho hLip).comp (radialComponentMap hp ho hR hpos hw)

def profileBMap : Lp (Space (k + p)) 2 (weightedVolume p D R w) →L[ℝ]
    Lp ℝ 2 ((profileBaseProbability p D R w).prod (beta p)) :=
  (profileRadiusMultiplier hp ho hR hpos hbound).comp (radialComponentMap hp ho hR hpos hw)

theorem profileAMap_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    profileAMap hp ho hR hpos hw hLip G =ᵐ[(profileBaseProbability p D R w).prod (beta p)]
      (fun q => radialBaseMap hp ho hR hpos hw G q +
        (q.2 * radialComponentMap hp ho hR hpos hw G q) • gradient R q.1) := by
  have hm := L2VectorMultiplier.map_ae (profileSlope R) profileSlope_measurable.aestronglyMeasurable
    a.coe_nonneg (profileSlope_bound hp ho hLip) (radialComponentMap hp ho hR hpos hw G)
  filter_upwards [Lp.coeFn_add (radialBaseMap hp ho hR hpos hw G)
    (profileSlopeMultiplier hp ho hLip (radialComponentMap hp ho hR hpos hw G)), hm] with q hq hq'
  change (radialBaseMap hp ho hR hpos hw G +
    profileSlopeMultiplier hp ho hLip (radialComponentMap hp ho hR hpos hw G)) q = _
  rw [hq]
  change radialBaseMap hp ho hR hpos hw G q +
    L2VectorMultiplier.map (profileSlope R) profileSlope_measurable.aestronglyMeasurable
      a.coe_nonneg (profileSlope_bound hp ho hLip) (radialComponentMap hp ho hR hpos hw G) q = _
  rw [hq', profileSlope, smul_smul, mul_comm]

theorem profileBMap_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    profileBMap hp ho hR hpos hw hbound G =ᵐ[(profileBaseProbability p D R w).prod (beta p)]
      (fun q => R q.1 * radialComponentMap hp ho hR hpos hw G q) := by
  have hm := L2VectorMultiplier.map_ae (fun q => interiorRadius D R q.1)
    ((interiorRadius_measurable ho hR).comp measurable_fst).aestronglyMeasurable
    C.coe_nonneg (profileRadius_bound hp ho hpos hbound) (radialComponentMap hp ho hR hpos hw G)
  filter_upwards [hm, profileProbability_ae_region hp ho.measurableSet R w] with q hq hreg
  refine hq.trans ?_
  rw [smul_eq_mul, interiorRadius_eq hreg.1, mul_comm]

theorem profileAMap_gradient_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    {f : Space (k + p) → ℝ} (hG : G =ᵐ[weightedVolume p D R w] gradient f) :
    profileAMap hp ho hR hpos hw hLip G =ᵐ[(profileBaseProbability p D R w).prod (beta p)] smoothProfileA f R := by
  filter_upwards [profileAMap_ae hp ho hR hpos hw hLip G,
    radialBaseMap_gradient_ae hp ho hR hpos hw G hG,
    radialComponentMap_gradient_ae hp ho hR hpos hw G hG] with q hq hb hr
  simpa only [smoothProfileA, hb, hr] using hq

theorem profileBMap_gradient_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    {f : Space (k + p) → ℝ} (hG : G =ᵐ[weightedVolume p D R w] gradient f) :
    profileBMap hp ho hR hpos hw hbound G =ᵐ[(profileBaseProbability p D R w).prod (beta p)] smoothProfileB f R := by
  filter_upwards [profileBMap_ae hp ho hR hpos hw hbound G,
    radialComponentMap_gradient_ae hp ho hR hpos hw G hG] with q hq hr
  simpa only [smoothProfileB, hr] using hq

theorem profileAMap_projection (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    profileAMap hp ho hR hpos hw hLip (angularVectorProjection hp ho hR hw G) =
      profileAMap hp ho hR hpos hw hLip G := by
  simp only [profileAMap, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    radialBaseMap_projection, radialComponentMap_projection]

theorem profileBMap_projection (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    profileBMap hp ho hR hpos hw hbound (angularVectorProjection hp ho hR hw G) =
      profileBMap hp ho hR hpos hw hbound G := by
  simp only [profileBMap, ContinuousLinearMap.comp_apply, radialComponentMap_projection]

end HotSpots.Barrel
