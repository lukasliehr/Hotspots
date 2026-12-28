import HotSpots.Sobolev.Cylinder.CylinderWeightedExtensionParity

/-! Weighted half/full equivalences. Their ranges are proved to be exactly
the fixed and negated spaces of the actual weighted reflection, and their
inverses are the constructed restriction maps. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

theorem mem_comap_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Submodule ℝ F) (L : E →L[ℝ] F) (u : E) :
    u ∈ S.comap L.toLinearMap ↔ L u ∈ S := Iff.rfl

namespace Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (W : Weight (slab (-A) A B))

def weightedEvenFullSpace : Submodule ℝ (graph W) :=
  (evenFullSpace A B).comap (toBaseGraph W).toLinearMap

def weightedOddFullSpace : Submodule ℝ (graph W) :=
  (oddFullSpace A B).comap (toBaseGraph W).toLinearMap

theorem mem_weightedEvenFullSpace_base (u : graph W) :
    u ∈ weightedEvenFullSpace W ↔ toBaseGraph W u ∈ evenFullSpace A B :=
  mem_comap_continuousLinearMap (evenFullSpace A B) (toBaseGraph W) u

theorem mem_weightedOddFullSpace_base (u : graph W) :
    u ∈ weightedOddFullSpace W ↔ toBaseGraph W u ∈ oddFullSpace A B :=
  mem_comap_continuousLinearMap (oddFullSpace A B) (toBaseGraph W) u

def weightedEvenSpaceBaseEquiv : weightedEvenFullSpace W ≃L[ℝ] evenFullSpace A B :=
  (graphEquiv W).symm.ofSubmodule' (evenFullSpace A B)

def weightedOddSpaceBaseEquiv : weightedOddFullSpace W ≃L[ℝ] oddFullSpace A B :=
  (graphEquiv W).symm.ofSubmodule' (oddFullSpace A B)

variable (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
  (ho : IsOpen B)

include hsym ho in
theorem mem_weightedEvenFullSpace (u : graph W) :
    u ∈ weightedEvenFullSpace W ↔ weightedGraphReflection W hsym u = u := by
  apply (mem_weightedEvenFullSpace_base W u).trans
  apply (mem_evenFullSpace A B (toBaseGraph W u)).trans
  constructor
  · intro hu
    apply toBaseGraph_injective W
    exact (weightedGraphReflection_toBase W hsym ho u).trans hu
  · intro hu
    exact (weightedGraphReflection_toBase W hsym ho u).symm.trans (congrArg (toBaseGraph W) hu)

include hsym ho in
theorem mem_weightedOddFullSpace (u : graph W) :
    u ∈ weightedOddFullSpace W ↔ weightedGraphReflection W hsym u = -u := by
  apply (mem_weightedOddFullSpace_base W u).trans
  apply (mem_oddFullSpace A B (toBaseGraph W u)).trans
  constructor
  · intro hu
    apply toBaseGraph_injective W
    exact (weightedGraphReflection_toBase W hsym ho u).trans (hu.trans ((toBaseGraph W).map_neg u).symm)
  · intro hu
    exact (weightedGraphReflection_toBase W hsym ho u).symm.trans
      ((congrArg (toBaseGraph W) hu).trans ((toBaseGraph W).map_neg u))

variable (hA : 0 < A) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (V : Weight (domain A B))

def weightedEvenExtensionEquiv : graph V ≃L[ℝ] weightedEvenFullSpace W :=
  (graphEquiv V).symm.trans ((evenExtensionEquiv hA ho hb hc hn).trans (weightedEvenSpaceBaseEquiv W).symm)

def weightedOddExtensionEquiv : mixedSpace hA ho hb hc hn V ≃L[ℝ] weightedOddFullSpace W :=
  (mixedBaseEquiv hA ho hb hc hn V).trans
    ((oddExtensionEquiv hA ho hb hc hn).trans (weightedOddSpaceBaseEquiv W).symm)

theorem weightedEvenExtensionEquiv_val (u : graph V) :
    (weightedEvenExtensionEquiv W ho hA hb hc hn V u).val = weightedEvenExtension hA ho hb hc hn V W u := rfl

theorem weightedOddExtensionEquiv_val (u : mixedSpace hA ho hb hc hn V) :
    (weightedOddExtensionEquiv W ho hA hb hc hn V u).val = weightedOddExtension hA ho hb hc hn V W u := rfl

theorem weightedEvenExtensionEquiv_symm (u : weightedEvenFullSpace W) :
    (weightedEvenExtensionEquiv W ho hA hb hc hn V).symm u = weightedRestrictPositive hA V W u.val := rfl

theorem weightedOddExtensionEquiv_symm (u : weightedOddFullSpace W) :
    ((weightedOddExtensionEquiv W ho hA hb hc hn V).symm u).val = weightedRestrictPositive hA V W u.val := rfl

end Cylinder
end HotSpots
