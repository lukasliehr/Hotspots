import HotSpots.Sobolev.Cylinder.CylinderWeightedExtensions
import HotSpots.Sobolev.Cylinder.CylinderWeightedReflection

/-! Reflection commutes with change of density on the actual weak graph.
The weighted extension maps consequently have the required parity. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
  (ho : IsOpen B)

include ho in
theorem weightedGraphReflection_toBase (u : graph W) :
    toBaseGraph W (weightedGraphReflection W hsym u) = graphReflection A B (toBaseGraph W u) := by
  apply Sobolev.scalarMap_injective (slab_open ho)
  apply Lp.ext
  have hl := (W.toBase_ae ℝ (scalarMap W (weightedGraphReflection W hsym u))).trans
    (W.base_absolutelyContinuous.ae_eq (weightedGraphReflection_scalar W hsym u))
  have hr := (graphReflection_scalar A B (toBaseGraph W u)).trans
    ((reflection_preserving A B).quasiMeasurePreserving.ae_eq (W.toBase_ae ℝ (scalarMap W u)))
  exact hl.trans hr.symm

variable (hA : 0 < A) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (V : Weight (domain A B))

theorem weightedEvenExtension_reflection (u : graph V) :
    weightedGraphReflection W hsym (weightedEvenExtension hA ho hb hc hn V W u) =
      weightedEvenExtension hA ho hb hc hn V W u := by
  apply (graphEquiv W).symm.injective
  change toBaseGraph W (weightedGraphReflection W hsym (weightedEvenExtension hA ho hb hc hn V W u)) =
    toBaseGraph W (weightedEvenExtension hA ho hb hc hn V W u)
  rw [weightedGraphReflection_toBase W hsym ho, weightedEvenExtension_toBase]
  exact evenExtension_reflection hA ho hb hc hn (toBaseGraph V u)

theorem weightedOddExtension_reflection (u : mixedSpace hA ho hb hc hn V) :
    weightedGraphReflection W hsym (weightedOddExtension hA ho hb hc hn V W u) =
      -weightedOddExtension hA ho hb hc hn V W u := by
  apply (graphEquiv W).symm.injective
  change toBaseGraph W (weightedGraphReflection W hsym (weightedOddExtension hA ho hb hc hn V W u)) =
    toBaseGraph W (-weightedOddExtension hA ho hb hc hn V W u)
  calc
    _ = graphReflection A B (toBaseGraph W (weightedOddExtension hA ho hb hc hn V W u)) :=
      weightedGraphReflection_toBase W hsym ho _
    _ = graphReflection A B (oddExtension hA ho hb hc hn (mixedToBase hA ho hb hc hn V u)) :=
      congrArg (graphReflection A B) (weightedOddExtension_toBase hA ho hb hc hn V W u)
    _ = -oddExtension hA ho hb hc hn (mixedToBase hA ho hb hc hn V u) :=
      oddExtension_reflection hA ho hb hc hn (mixedToBase hA ho hb hc hn V u)
    _ = -toBaseGraph W (weightedOddExtension hA ho hb hc hn V W u) :=
      congrArg Neg.neg (weightedOddExtension_toBase hA ho hb hc hn V W u).symm
    _ = _ := ((toBaseGraph W).map_neg _).symm

end HotSpots.Cylinder
