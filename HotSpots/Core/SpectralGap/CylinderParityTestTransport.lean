import HotSpots.Sobolev.Cylinder.CylinderWeightedParityEquivalences
import HotSpots.Sobolev.Cylinder.CylinderParityProjections

/-! Every same-parity full test is an actual half extension. Pairings
with the opposite parity vanish in scalar L2 and in energy separately. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

theorem weighted_opposite_scalar (u v : graph W)
    (hu : weightedGraphReflection W hsym u = u) (hv : weightedGraphReflection W hsym v = -v) :
    inner ℝ (scalarMap W u) (scalarMap W v) = 0 :=
  Involution.opposite_pairing (weightedGraphReflection W hsym).toContinuousLinearMap
    (scalarMap W) (weightedGraphReflection_scalar_inner W hsym) hu hv

theorem weighted_opposite_energy (u v : graph W)
    (hu : weightedGraphReflection W hsym u = u) (hv : weightedGraphReflection W hsym v = -v) :
    energy W u v = 0 :=
  Involution.opposite_pairing (weightedGraphReflection W hsym).toContinuousLinearMap
    (gradientMap W) (weightedGraphReflection_energy W hsym) hu hv

variable (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (V : Weight (domain A B))

theorem weightedEvenExtension_onto_even (u : graph W) (hu : weightedGraphReflection W hsym u = u) :
    ∃ v, weightedEvenExtension hA ho hb hc hn V W v = u := by
  let z : weightedEvenFullSpace W := ⟨u, (mem_weightedEvenFullSpace W hsym ho u).mpr hu⟩
  obtain ⟨v, hv⟩ := (weightedEvenExtensionEquiv W ho hA hb hc hn V).surjective z
  exact ⟨v, (weightedEvenExtensionEquiv_val W ho hA hb hc hn V v).symm.trans (congrArg Subtype.val hv)⟩

theorem weightedOddExtension_onto_odd (u : graph W) (hu : weightedGraphReflection W hsym u = -u) :
    ∃ v, weightedOddExtension hA ho hb hc hn V W v = u := by
  let z : weightedOddFullSpace W := ⟨u, (mem_weightedOddFullSpace W hsym ho u).mpr hu⟩
  let v : mixedSpace hA ho hb hc hn V := (weightedOddExtensionEquiv W ho hA hb hc hn V).symm z
  refine ⟨v, ?_⟩
  apply (weightedOddExtensionEquiv_val W ho hA hb hc hn V v).symm.trans
  exact congrArg Subtype.val ((weightedOddExtensionEquiv W ho hA hb hc hn V).apply_symm_apply z)

theorem even_test_is_extension (u : graph W) :
    ∃ v, weightedEvenExtension hA ho hb hc hn V W v = weightedEven W hsym u :=
  weightedEvenExtension_onto_even W hsym hA ho hb hc hn V _ (weightedEven_reflection W hsym ho u)

theorem odd_test_is_extension (u : graph W) :
    ∃ v, weightedOddExtension hA ho hb hc hn V W v = weightedOdd W hsym u :=
  weightedOddExtension_onto_odd W hsym hA ho hb hc hn V _ (weightedOdd_reflection W hsym ho u)

theorem even_extension_odd_test_scalar (u : graph V) (v : graph W) :
    inner ℝ (scalarMap W (weightedEvenExtension hA ho hb hc hn V W u))
      (scalarMap W (weightedOdd W hsym v)) = 0 :=
  weighted_opposite_scalar W hsym _ _ (weightedEvenExtension_reflection W hsym ho hA hb hc hn V u)
    (weightedOdd_reflection W hsym ho v)

theorem even_extension_odd_test_energy (u : graph V) (v : graph W) :
    energy W (weightedEvenExtension hA ho hb hc hn V W u) (weightedOdd W hsym v) = 0 :=
  weighted_opposite_energy W hsym _ _ (weightedEvenExtension_reflection W hsym ho hA hb hc hn V u)
    (weightedOdd_reflection W hsym ho v)

theorem odd_extension_even_test_scalar (u : mixedSpace hA ho hb hc hn V) (v : graph W) :
    inner ℝ (scalarMap W (weightedOddExtension hA ho hb hc hn V W u))
      (scalarMap W (weightedEven W hsym v)) = 0 := by
  exact (real_inner_comm _ _).trans
    (weighted_opposite_scalar W hsym _ _ (weightedEven_reflection W hsym ho v)
      (weightedOddExtension_reflection W hsym ho hA hb hc hn V u))

theorem odd_extension_even_test_energy (u : mixedSpace hA ho hb hc hn V) (v : graph W) :
    energy W (weightedOddExtension hA ho hb hc hn V W u) (weightedEven W hsym v) = 0 := by
  exact (energy_symm W _ _).trans
    (weighted_opposite_energy W hsym _ _ (weightedEven_reflection W hsym ho v)
      (weightedOddExtension_reflection W hsym ho hA hb hc hn V u))

end HotSpots.Cylinder
