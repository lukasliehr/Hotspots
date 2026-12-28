import HotSpots.Barrel.OuterTrace.BarrelRayAssembly
import HotSpots.Barrel.Angular.L2InnerMultiplier

/-! Actual L2 scalar samples and unaveraged radial derivatives. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

theorem fiberL2_norm_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (k p : ℕ) (G : Lp (Space (k + p)) 2 μ) :
    ‖fiberL2 μ k p G‖ ≤ ‖G‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [fiberL2_ae μ k p G] with x hx
  rw [hx]
  exact fiberMap_norm_le k p (G x)

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)}
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hpos : ∀ x ∈ D, 0 < R x) {w : Space k → ℝ≥0∞} (hw : Measurable w)
  [IsProbabilityMeasure (weightedVolume p D R w)]

section Scalar
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def rayPullback : Lp E 2 (weightedVolume p D R w) →L[ℝ]
    Lp E 2 ((beta p).prod (rayParameterMeasure p D R w)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (rayAssembly D R)
    (rayAssembly_preserving ho hR hp hpos hw)).toContinuousLinearMap

theorem rayPullback_ae (f : Lp E 2 (weightedVolume p D R w)) :
    rayPullback hp ho hR hpos hw E f =ᵐ[(beta p).prod (rayParameterMeasure p D R w)]
      f ∘ rayAssembly D R :=
  Lp.coeFn_compMeasurePreserving f (rayAssembly_preserving ho hR hp hpos hw)

theorem rayPullback_of_representative (f : Lp E 2 (weightedVolume p D R w))
    {g : Space (k + p) → E} (he : f =ᵐ[weightedVolume p D R w] g) :
    rayPullback hp ho hR hpos hw E f =ᵐ[(beta p).prod (rayParameterMeasure p D R w)]
      g ∘ rayAssembly D R :=
  (rayPullback_ae hp ho hR hpos hw E f).trans
    ((rayAssembly_preserving ho hR hp hpos hw).quasiMeasurePreserving.ae_eq he)

theorem rayPullback_norm (f : Lp E 2 (weightedVolume p D R w)) :
    ‖rayPullback hp ho hR hpos hw E f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (rayAssembly D R)
    (rayAssembly_preserving ho hR hp hpos hw)).norm_map f

end Scalar

def rayFiberDirection (z : ℝ × (Space k × Polar.UnitSphere p)) : Space p :=
  interiorRadius D R z.2.1 • (z.2.2 : Space p)

include ho hR in
theorem rayFiberDirection_measurable :
    Measurable (rayFiberDirection (p := p) (D := D) (R := R)) :=
  ((interiorRadius_measurable ho hR).comp measurable_snd.fst).smul
    (measurable_subtype_coe.comp measurable_snd.snd)

include hpos in
theorem rayFiberDirection_norm (z : ℝ × (Space k × Polar.UnitSphere p)) :
    ‖rayFiberDirection (D := D) (R := R) z‖ = interiorRadius D R z.2.1 := by
  rw [rayFiberDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (interiorRadius_pos hpos _),
    mem_sphere_zero_iff_norm.mp z.2.2.2, mul_one]

variable {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

include hp ho hpos hbound in
theorem rayFiberDirection_bound :
    ∀ᵐ z ∂(beta p).prod (rayParameterMeasure p D R w),
      ‖rayFiberDirection (D := D) (R := R) z‖ ≤ (C : ℝ) := by
  filter_upwards [ray_ae_region ho hp w] with z hz
  rw [rayFiberDirection_norm hpos, interiorRadius_eq hz.2]
  exact hbound _ hz.2

def rayDerivativeMap :
    Lp (Space (k + p)) 2 (weightedVolume p D R w) →L[ℝ]
      Lp ℝ 2 ((beta p).prod (rayParameterMeasure p D R w)) :=
  (L2InnerMultiplier.map (rayFiberDirection (D := D) (R := R))
    (rayFiberDirection_measurable ho hR).aestronglyMeasurable C.coe_nonneg
    (rayFiberDirection_bound hp ho hpos hbound)).comp
      ((rayPullback hp ho hR hpos hw (Space p)).comp
        (fiberL2 (weightedVolume p D R w) k p))

theorem rayDerivativeMap_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    rayDerivativeMap hp ho hR hpos hw hbound G =ᵐ[
        (beta p).prod (rayParameterMeasure p D R w)]
      (fun z => interiorRadius D R z.2.1 *
        inner ℝ (fiberMap k p (G (rayAssembly D R z))) (z.2.2 : Space p)) := by
  have hi := L2InnerMultiplier.map_ae (rayFiberDirection (D := D) (R := R))
    (rayFiberDirection_measurable ho hR).aestronglyMeasurable C.coe_nonneg
    (rayFiberDirection_bound hp ho hpos hbound)
    (rayPullback hp ho hR hpos hw (Space p) (fiberL2 (weightedVolume p D R w) k p G))
  have hg := rayPullback_of_representative hp ho hR hpos hw (Space p)
    (fiberL2 (weightedVolume p D R w) k p G) (fiberL2_ae _ k p G)
  filter_upwards [hi, hg] with z hzi hzg
  dsimp only [rayDerivativeMap, ContinuousLinearMap.comp_apply]
  rw [hzi, hzg]
  simp only [rayFiberDirection, Function.comp_def, real_inner_smul_left, real_inner_comm]

theorem rayDerivativeMap_norm_le (G : Lp (Space (k + p)) 2 (weightedVolume p D R w)) :
    ‖rayDerivativeMap hp ho hR hpos hw hbound G‖ ≤
      (C : ℝ) * ‖fiberL2 (weightedVolume p D R w) k p G‖ := by
  have hi := L2InnerMultiplier.value_norm_le (rayFiberDirection (D := D) (R := R))
    (rayFiberDirection_measurable ho hR).aestronglyMeasurable C.coe_nonneg
    (rayFiberDirection_bound hp ho hpos hbound)
    (rayPullback hp ho hR hpos hw (Space p) (fiberL2 (weightedVolume p D R w) k p G))
  simpa only [rayPullback_norm] using! hi

end HotSpots.Barrel
