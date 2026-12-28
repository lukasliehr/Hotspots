import HotSpots.Barrel.Angular.BarrelPolarMeasure
import HotSpots.Barrel.Angular.LpEmbeddingEquivalence
import HotSpots.Barrel.Angular.ProductL2Projection

/-! The actual angular L2 projection transported through the barrel's
proved polar isometry. Its range is described by almost-everywhere profiles. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) {w : Space k → ℝ≥0∞} (hw : Measurable w)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local instance sphere_probability : IsProbabilityMeasure (Polar.sphereProbability p) :=
  Polar.sphereProbability_isProbability (NeZero.pos p)

def polarEquiv : Lp E 2 (weightedVolume p D R w) ≃ₗᵢ[ℝ]
    Lp E 2 ((weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)) := by
  let : Nonempty ((Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :=
    ⟨((0, ⟨1, by norm_num⟩), Polar.baseDirection hp)⟩
  exact MeasureTransport.pullbackEquiv (weighted_angularAssembly_preserving hp ho hR hw)
    (angularAssembly_measurableEmbedding k p)

omit [CompleteSpace E] [NeZero p] in
theorem polarEquiv_ae (F : Lp E 2 (weightedVolume p D R w)) :
    polarEquiv hp ho hR hw F =ᵐ[(weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)]
      (fun z => F (angularAssembly k p z)) :=
  Lp.coeFn_compMeasurePreserving F (weighted_angularAssembly_preserving hp ho hR hw)

def angularProjection : Lp E 2 (weightedVolume p D R w) →L[ℝ] Lp E 2 (weightedVolume p D R w) :=
  (polarEquiv hp ho hR hw).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ProductAverage.projection (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)).comp
      (polarEquiv hp ho hR hw).toContinuousLinearEquiv.toContinuousLinearMap)

theorem angularProjection_polar (F : Lp E 2 (weightedVolume p D R w)) :
    polarEquiv hp ho hR hw (angularProjection hp ho hR hw F) =
      ProductAverage.projection (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
        (polarEquiv hp ho hR hw F) :=
  (polarEquiv hp ho hR hw).apply_symm_apply _

theorem angularProjection_norm_le (F : Lp E 2 (weightedVolume p D R w)) :
    ‖angularProjection hp ho hR hw F‖ ≤ ‖F‖ := by
  rw [← (polarEquiv hp ho hR hw).norm_map (angularProjection hp ho hR hw F), angularProjection_polar,
    ← (polarEquiv hp ho hR hw).norm_map F]
  exact ProductAverage.projection_norm_le _ _ _

theorem angularProjection_idempotent (F : Lp E 2 (weightedVolume p D R w)) :
    angularProjection hp ho hR hw (angularProjection hp ho hR hw F) = angularProjection hp ho hR hw F := by
  apply (polarEquiv hp ho hR hw).injective
  simp only [angularProjection_polar]
  exact ProductAverage.projection_idempotent _ _ _

theorem angularProjection_orthogonal (F G : Lp E 2 (weightedVolume p D R w)) :
    inner ℝ (angularProjection hp ho hR hw F) (G - angularProjection hp ho hR hw G) = 0 := by
  rw [← (polarEquiv hp ho hR hw).inner_map_map, map_sub, angularProjection_polar, angularProjection_polar]
  exact ProductAverage.projection_orthogonal _ _ _ _

theorem angularProjection_range (F : Lp E 2 (weightedVolume p D R w)) :
    angularProjection hp ho hR hw F = F ↔
      ∃ g : Lp E 2 (weightedPhysicalMeasure p D R w),
        (fun z => F (angularAssembly k p z)) =ᵐ[
          (weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)] (fun z => g z.1) := by
  rw [← (polarEquiv hp ho hR hw).injective.eq_iff, angularProjection_polar,
    ProductAverage.projection_fixed_iff_ae]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, (polarEquiv_ae hp ho hR hw F).symm.trans hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, (polarEquiv_ae hp ho hR hw F).trans hg⟩

end HotSpots.Barrel
