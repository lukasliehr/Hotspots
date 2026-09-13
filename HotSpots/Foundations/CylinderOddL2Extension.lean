import HotSpots.Foundations.CylinderWeightedExtensionRepresentatives
import HotSpots.Foundations.CylinderHalfWeights
import HotSpots.Foundations.L2RestrictionOperators

/-! Odd extension on the actual scalar L2 spaces, with its graph and
bounded-input identities. This permits heat transport by spectral limits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

def oddScalarReflection : ScalarL2 W →L[ℝ] ScalarL2 W :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (reflection n)
    (weighted_reflection_preserving W hsym)).toContinuousLinearMap

theorem oddScalarReflection_ae (f : ScalarL2 W) : oddScalarReflection W hsym f =ᵐ[W.measure]
    (fun z => f (reflection n z)) :=
  Lp.coeFn_compMeasurePreserving f (weighted_reflection_preserving W hsym)

def oddL2Extension : ScalarL2 (positiveWeight hA W) →L[ℝ] ScalarL2 W :=
  L2Restriction.extendL (domain_open ho).measurableSet (positiveWeight_measure hA W ho) -
    (oddScalarReflection W hsym).comp
      (L2Restriction.extendL (domain_open ho).measurableSet (positiveWeight_measure hA W ho))

theorem oddL2Extension_ae (f : ScalarL2 (positiveWeight hA W)) :
    oddL2Extension hA ho W hsym f =ᵐ[W.measure] (fun z =>
      (domain A B).indicator f z - (domain A B).indicator f (reflection n z)) := by
  let e := L2Restriction.extend (domain_open ho).measurableSet (positiveWeight_measure hA W ho) f
  have he := L2Restriction.extend_ae (domain_open ho).measurableSet (positiveWeight_measure hA W ho) f
  have hr := (weighted_reflection_preserving W hsym).quasiMeasurePreserving.ae_eq he
  change e - oddScalarReflection W hsym e =ᵐ[W.measure] _
  filter_upwards [Lp.coeFn_sub e (oddScalarReflection W hsym e), he, hr,
    oddScalarReflection_ae W hsym e] with z hs hz hrz hez
  change e (reflection n z) = (domain A B).indicator f (reflection n z) at hrz
  rw [hs, Pi.sub_apply, hz, hez, hrz]

include ho in
theorem positiveWeight_ac : (positiveWeight hA W).measure ≪ W.measure := by
  rw [positiveWeight_measure hA W ho]
  exact Measure.absolutelyContinuous_restrict

include ho in
theorem negativeWeight_ac : (negativeWeight hA W).measure ≪ W.measure := by
  rw [negativeWeight_measure hA W ho]
  exact Measure.absolutelyContinuous_restrict

theorem ae_of_halves {P : Space (n + 1) → Prop}
    (hneg : ∀ᵐ x ∂(negativeWeight hA W).measure, P x)
    (hpos : ∀ᵐ x ∂(positiveWeight hA W).measure, P x) : ∀ᵐ x ∂W.measure, P x := by
  rw [weighted_half_measure_split hA W, ae_add_measure_iff]
  exact ⟨hneg, hpos⟩

theorem oddL2Extension_right (f : ScalarL2 (positiveWeight hA W)) :
    oddL2Extension hA ho W hsym f =ᵐ[(positiveWeight hA W).measure] f := by
  filter_upwards [(positiveWeight_ac hA ho W).ae_eq (oddL2Extension_ae hA ho W hsym f),
    (positiveWeight hA W).ae_iff.mpr (ae_restrict_mem (domain_open ho).measurableSet)] with z he hz
  have hr : reflection n z ∉ domain A B := by
    intro hr
    change (-(coordinate n z).1 ∈ Ioo 0 A) ∧ (coordinate n z).2 ∈ B at hr
    exact (not_lt_of_ge (neg_nonpos.mpr hz.1.1.le)) hr.1.1
  rw [he, indicator_of_mem hz, indicator_of_notMem hr, sub_zero]

theorem oddL2Extension_left (f : ScalarL2 (positiveWeight hA W)) :
    oddL2Extension hA ho W hsym f =ᵐ[(negativeWeight hA W).measure]
      (fun z => -f (reflection n z)) := by
  filter_upwards [(negativeWeight_ac hA ho W).ae_eq (oddL2Extension_ae hA ho W hsym f),
    (negativeWeight hA W).ae_iff.mpr (ae_restrict_mem (slab_open ho).measurableSet)] with z he hz
  have hn : z ∉ domain A B := fun hx => (not_lt_of_ge hx.1.1.le) hz.1.2
  have hr : reflection n z ∈ domain A B := by
    change (-(coordinate n z).1 ∈ Ioo 0 A) ∧ (coordinate n z).2 ∈ B
    exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
  rw [he, indicator_of_notMem hn, indicator_of_mem hr, zero_sub]

theorem oddL2Extension_graph (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (u : mixedSpace hA ho hb hc hn (positiveWeight hA W)) :
    oddL2Extension hA ho W hsym (scalarMap (positiveWeight hA W) u.val) =
      scalarMap W (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W u) := by
  apply Lp.ext
  apply ae_of_halves hA W
  · exact (oddL2Extension_left hA ho W hsym _).trans
      (weightedOddExtension_scalar_left hA ho hb hc hn (positiveWeight hA W) W
        (negativeWeight hA W) u).symm
  · exact (oddL2Extension_right hA ho W hsym _).trans
      (weightedOddExtension_scalar_right hA ho hb hc hn (positiveWeight hA W) W u).symm

theorem oddL2Extension_norm_bound (f : ScalarL2 (positiveWeight hA W)) {C : ℝ}
    (hf : ∀ᵐ x ∂(positiveWeight hA W).measure, ‖f x‖ ≤ C) :
    ∀ᵐ x ∂W.measure, ‖oddL2Extension hA ho W hsym f x‖ ≤ C := by
  apply ae_of_halves hA W
  · have hp := (weighted_positive_reflection_preserving hA W hsym).quasiMeasurePreserving.ae hf
    filter_upwards [oddL2Extension_left hA ho W hsym f, hp] with x he hx
    simpa only [he, norm_neg] using hx
  · filter_upwards [oddL2Extension_right hA ho W hsym f, hf] with x he hx
    simpa only [he] using hx

end HotSpots.Cylinder
