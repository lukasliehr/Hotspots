import HotSpots.Barrel.Angular.BarrelAngularGradient

/-! The fiber axis is null for actual weighted barrel volume. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

theorem radialDirection_norm {p : ℕ} {w : Space p} (hw : w ≠ 0) : ‖radialDirection w‖ = 1 := by
  simp [radialDirection, norm_smul, norm_ne_zero_iff.mpr hw]

theorem radialDirection_assembly {k p : ℕ}
    (q : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :
    radialDirection (fiberMap k p (angularAssembly k p q)) = (q.2 : Space p) := by
  unfold radialDirection
  rw [fiberMap_apply, angularAssembly_radius, angularAssembly_coordinates, smul_smul,
    inv_mul_cancel₀ (ne_of_gt q.1.2.2.out), one_smul]

theorem angularAssembly_fiber_ne_zero {k p : ℕ}
    (q : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :
    fiberMap k p (angularAssembly k p q) ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [fiberMap_apply, angularAssembly_radius]
  exact ne_of_gt q.1.2.2.out

theorem weightedVolume_axis_null {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
    {w : Space k → ℝ≥0∞} (hw : Measurable w) :
    ∀ᵐ z ∂weightedVolume p D R w, fiberMap k p z ≠ 0 := by
  rw [← (weighted_angularAssembly_preserving hp ho hR hw).map_eq]
  apply (angularAssembly_measurableEmbedding k p).ae_map_iff.mpr
  exact Eventually.of_forall angularAssembly_fiber_ne_zero

theorem angularIntegral_gradient_ae {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
    {w : Space k → ℝ≥0∞} (hw : Measurable w) {f : Space (k + p) → ℝ}
    {L : ℝ≥0} (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    gradient (angularIntegral f) =ᵐ[weightedVolume p D R w] angularGradient f :=
  (weightedVolume_axis_null hp ho hR hw).mono fun _ hz => angularIntegral_gradient hp hf hL hz

end HotSpots.Barrel
