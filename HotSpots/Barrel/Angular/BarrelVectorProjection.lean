import HotSpots.Barrel.Angular.ProductGradientFormula
import HotSpots.Barrel.Angular.BarrelAngularAxis

/-! The actual angular projection of gradient fields in the original
weighted Euclidean barrel, with exact energy splitting. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace HotSpots.Barrel

def polarDirection (k p : ℕ)
    (q : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) : Space p := q.2

theorem polarDirection_continuous (k p : ℕ) : Continuous (polarDirection k p) := by
  exact continuous_subtype_val.comp continuous_snd

theorem polarDirection_norm (k p : ℕ)
    (q : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) : ‖polarDirection k p q‖ = 1 := by
  simpa only [polarDirection, mem_sphere_zero_iff_norm] using q.2.2

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) {w : Space k → ℝ≥0∞} (hw : Measurable w)

local instance vector_sphere_probability : IsProbabilityMeasure (Polar.sphereProbability p) :=
  Polar.sphereProbability_isProbability (NeZero.pos p)

def polarVectorProjection :
    Lp (Space (k + p)) 2 ((weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)) →L[ℝ]
    Lp (Space (k + p)) 2 ((weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)) :=
  ProductGradient.projection (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    (polarDirection k p) (polarDirection_continuous k p).aestronglyMeasurable
    (Eventually.of_forall (polarDirection_norm k p)) k

def angularVectorProjection :
    Lp (Space (k + p)) 2 (weightedVolume p D R w) →L[ℝ] Lp (Space (k + p)) 2 (weightedVolume p D R w) :=
  (polarEquiv hp ho hR hw).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (polarVectorProjection.comp (polarEquiv hp ho hR hw).toContinuousLinearEquiv.toContinuousLinearMap)

theorem angularVectorProjection_polar (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    polarEquiv hp ho hR hw (angularVectorProjection hp ho hR hw G) =
      polarVectorProjection (polarEquiv hp ho hR hw G) :=
  (polarEquiv hp ho hR hw).apply_symm_apply _

theorem angularVectorProjection_norm_le (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖angularVectorProjection hp ho hR hw G‖ ≤ ‖G‖ := by
  rw [← (polarEquiv hp ho hR hw).norm_map (angularVectorProjection hp ho hR hw G),
    angularVectorProjection_polar, ← (polarEquiv hp ho hR hw).norm_map G]
  exact ProductGradient.projection_norm_le _ _ _ _ _ _ _

theorem angularVectorProjection_idempotent (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    angularVectorProjection hp ho hR hw (angularVectorProjection hp ho hR hw G) =
      angularVectorProjection hp ho hR hw G := by
  apply (polarEquiv hp ho hR hw).injective
  simp only [angularVectorProjection_polar]
  exact ProductGradient.projection_idempotent _ _ _ _ _ _ _

theorem angularVectorProjection_orthogonal (F G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    inner ℝ (angularVectorProjection hp ho hR hw F) (G - angularVectorProjection hp ho hR hw G) = 0 := by
  rw [← (polarEquiv hp ho hR hw).inner_map_map, map_sub,
    angularVectorProjection_polar, angularVectorProjection_polar]
  exact ProductGradient.projection_orthogonal _ _ _ _ _ _ _ _

theorem angularVectorProjection_norm_square_split (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖G‖ ^ 2 = ‖angularVectorProjection hp ho hR hw G‖ ^ 2 +
      ‖G - angularVectorProjection hp ho hR hw G‖ ^ 2 := by
  have h := norm_add_sq_real (angularVectorProjection hp ho hR hw G)
    (G - angularVectorProjection hp ho hR hw G)
  have he : angularVectorProjection hp ho hR hw G + (G - angularVectorProjection hp ho hR hw G) = G := by abel
  rw [he, angularVectorProjection_orthogonal, mul_zero, add_zero] at h
  exact h

end HotSpots.Barrel
