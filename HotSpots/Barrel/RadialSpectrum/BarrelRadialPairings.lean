import HotSpots.Barrel.RadialSpectrum.BarrelRadialScalar

/-! The actual radial pullback preserves pairings on its radial subspace. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem radialScalarInverse_inner (g h : Lp E 2 ((profileBaseProbability p D R w).prod (beta p))) :
    inner ℝ (radialScalarInverse hp ho hR hpos hw g) (radialScalarInverse hp ho hR hpos hw h) = inner ℝ g h := by
  have hi := norm_add_sq_real (radialScalarInverse hp ho hR hpos hw g) (radialScalarInverse hp ho hR hpos hw h)
  rw [← map_add, radialScalarInverse_norm, radialScalarInverse_norm, radialScalarInverse_norm] at hi
  linarith [norm_add_sq_real g h]

theorem radialScalarMap_inner (F G : Lp E 2 (weightedVolume p D R w))
    (hF : angularProjection hp ho hR hw F = F) (hG : angularProjection hp ho hR hw G = G) :
    inner ℝ (radialScalarMap hp ho hR hpos hw F) (radialScalarMap hp ho hR hpos hw G) = inner ℝ F G := by
  have h := radialScalarInverse_inner hp ho hR hpos hw (radialScalarMap hp ho hR hpos hw F)
    (radialScalarMap hp ho hR hpos hw G)
  rw [radialScalarInverse_map, radialScalarInverse_map, hF, hG] at h
  exact h.symm

end HotSpots.Barrel
