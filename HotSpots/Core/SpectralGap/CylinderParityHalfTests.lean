import HotSpots.Core.SpectralGap.CylinderParityEigenRestriction

/-! Explicit half-domain tests whose extensions are the two actual
parity projections of an arbitrary full graph test. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
  (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (V : Weight (domain A B))

def evenHalfTest (u : graph W) : graph V :=
  (weightedEvenExtensionEquiv W ho hA hb hc hn V).symm
    ⟨weightedEven W hsym u, (mem_weightedEvenFullSpace W hsym ho _).mpr (weightedEven_reflection W hsym ho u)⟩

def oddHalfTest (u : graph W) : mixedSpace hA ho hb hc hn V :=
  (weightedOddExtensionEquiv W ho hA hb hc hn V).symm
    ⟨weightedOdd W hsym u, (mem_weightedOddFullSpace W hsym ho _).mpr (weightedOdd_reflection W hsym ho u)⟩

theorem evenHalfTest_extension (u : graph W) :
    weightedEvenExtension hA ho hb hc hn V W (evenHalfTest W hsym hA ho hb hc hn V u) = weightedEven W hsym u :=
  extension_inverse_val (weightedEvenFullSpace W) (weightedEvenExtensionEquiv W ho hA hb hc hn V).toEquiv
    (weightedEvenExtension hA ho hb hc hn V W) (weightedEvenExtensionEquiv_val W ho hA hb hc hn V)
    ⟨weightedEven W hsym u, (mem_weightedEvenFullSpace W hsym ho _).mpr (weightedEven_reflection W hsym ho u)⟩

theorem oddHalfTest_extension (u : graph W) :
    weightedOddExtension hA ho hb hc hn V W (oddHalfTest W hsym hA ho hb hc hn V u) = weightedOdd W hsym u :=
  extension_inverse_val (weightedOddFullSpace W) (weightedOddExtensionEquiv W ho hA hb hc hn V).toEquiv
    (weightedOddExtension hA ho hb hc hn V W) (weightedOddExtensionEquiv_val W ho hA hb hc hn V)
    ⟨weightedOdd W hsym u, (mem_weightedOddFullSpace W hsym ho _).mpr (weightedOdd_reflection W hsym ho u)⟩

end HotSpots.Cylinder
