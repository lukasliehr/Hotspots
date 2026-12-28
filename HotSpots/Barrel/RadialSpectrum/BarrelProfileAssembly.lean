import HotSpots.Barrel.RadialSpectrum.BarrelProfileRepresentatives

/-! Actual reconstruction from normalized radius and angle. The inverse of
the real-radius embedding agrees with the positive physical radius on the
full-measure profile region. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

def profilePoint {k : ℕ} (D : Set (Space k)) (R : Space k → ℝ) (q : Space k × ℝ) :
    Space k × Polar.PositiveRadius := by
  let : Nonempty (Space k × Polar.PositiveRadius) := ⟨(0, ⟨1, by norm_num⟩)⟩
  exact (physicalValue_embedding k).invFun (MeasureTransport.fiberScale (interiorRadius D R) q)

theorem profilePoint_apply {k : ℕ} {D : Set (Space k)} {R : Space k → ℝ}
    {q : Space k × ℝ} (hx : q.1 ∈ D) (hr : 0 < R q.1 * q.2) :
    profilePoint D R q = (q.1, ⟨R q.1 * q.2, hr⟩) := by
  let : Nonempty (Space k × Polar.PositiveRadius) := ⟨(0, ⟨1, by norm_num⟩)⟩
  have he : MeasureTransport.fiberScale (interiorRadius D R) q =
      physicalValue (q.1, (⟨R q.1 * q.2, hr⟩ : Polar.PositiveRadius)) := by
    simp only [MeasureTransport.fiberScale, physicalValue, interiorRadius_eq hx]
  change (physicalValue_embedding k).invFun _ = _
  rw [he]
  exact (physicalValue_embedding k).leftInverse_invFun _

def profileAssembly {k p : ℕ} (D : Set (Space k)) (R : Space k → ℝ)
    (q : (Space k × ℝ) × Polar.UnitSphere p) : Space (k + p) :=
  angularAssembly k p (profilePoint D R q.1, q.2)

theorem profileAssembly_apply {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}
    {q : (Space k × ℝ) × Polar.UnitSphere p} (hx : q.1.1 ∈ D) (hr : 0 < R q.1.1 * q.1.2) :
    profileAssembly D R q = (coordinates k p).symm (q.1.1, (R q.1.1 * q.1.2) • (q.2 : Space p)) := by
  rw [profileAssembly, profilePoint_apply hx hr]
  rfl

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]

include hp ho hR hpos hw in
theorem profilePoint_preserving : MeasurePreserving (profilePoint D R)
    ((profileBaseProbability p D R w).prod (beta p)) (weightedPhysicalMeasure p D R w) := by
  let : Nonempty (Space k × Polar.PositiveRadius) := ⟨(0, ⟨1, by norm_num⟩)⟩
  have h := (MeasureTransport.inverse_preserving (physicalValue_interior_preserving ho hR hw)
    (physicalValue_embedding k)).comp (profileScale_interior_preserving hp ho hR hpos hw)
  rw [physicalProbability_eq hp ho hR hw] at h
  exact h

include hp ho hR hpos hw in
theorem profileAssembly_preserving : MeasurePreserving (profileAssembly D R)
    (((profileBaseProbability p D R w).prod (beta p)).prod (Polar.sphereProbability p)) (weightedVolume p D R w) :=
  (weighted_angularAssembly_preserving hp ho hR hw).comp
    ((profilePoint_preserving hp ho hR hpos hw).prod (MeasurePreserving.id (Polar.sphereProbability p)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem physicalProfileEquiv_ae (F : Lp E 2 (weightedPhysicalMeasure p D R w)) :
    physicalProfileEquiv hp ho hR hpos hw F =ᵐ[(profileBaseProbability p D R w).prod (beta p)]
      F ∘ profilePoint D R := by
  let : Nonempty (Space k × Polar.PositiveRadius) := ⟨(0, ⟨1, by norm_num⟩)⟩
  have he : F =ᵐ[weightedPhysicalMeasure p D R w]
      (F ∘ (physicalValue_embedding k).invFun) ∘ physicalValue := by
    exact Eventually.of_forall fun q => congrArg F ((physicalValue_embedding k).leftInverse_invFun q).symm
  have h := physicalProfileEquiv_of_representative hp ho hR hpos hw F he
  filter_upwards [h, profileProbability_ae_region hp ho.measurableSet R w] with q hq hreg
  rw [hq]
  change F ((physicalValue_embedding k).invFun (q.1, R q.1 * q.2)) =
    F ((physicalValue_embedding k).invFun (MeasureTransport.fiberScale (interiorRadius D R) q))
  simp only [MeasureTransport.fiberScale, interiorRadius_eq hreg.1]

end HotSpots.Barrel
