import HotSpots.Sobolev.Cylinder.SlabZeroExtension
import HotSpots.Sobolev.Cylinder.WeightedDomainRestriction
import HotSpots.Sobolev.Cylinder.WeightedSlabSplit

/-! Zero extension for actual weighted slab graphs and exact a.e.
representatives on each side of the attaching face. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a < c) (hcb : c < b)
  (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab a b B)) (V : Weight (slab c b B))
  (u : graph V) (h0 : weightedSlabTrace hcb ho hb hc hn false V u = 0)

def weightedZeroRightExtension : graph W :=
  fromBaseGraph W (zeroRightExtension hac hcb ho hb hc hn (toBaseGraph V u) h0)

theorem weightedZeroRightExtension_scalar_right :
    scalarMap W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0) =ᵐ[V.measure] scalarMap V u := by
  apply (scalar_fromBase_subset W V (slab_mono hac.le le_rfl) _).trans
  apply (V.absolutelyContinuous.ae_eq (zeroRightExtension_scalar_right hac hcb ho hb hc hn (toBaseGraph V u) h0)).trans
  exact scalar_toBaseGraph_ae V u

theorem weightedZeroRightExtension_gradient_right :
    gradientMap W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0) =ᵐ[V.measure] gradientMap V u := by
  apply (gradient_fromBase_subset W V (slab_mono hac.le le_rfl) _).trans
  apply (V.absolutelyContinuous.ae_eq (zeroRightExtension_gradient_right hac hcb ho hb hc hn (toBaseGraph V u) h0)).trans
  exact gradient_toBaseGraph_ae V u

theorem weightedZeroRightExtension_scalar_left (L : Weight (slab a c B)) :
    scalarMap W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0) =ᵐ[L.measure] (fun _ => 0) :=
  (scalar_fromBase_subset W L (slab_mono le_rfl hcb.le) _).trans
    (L.absolutelyContinuous.ae_eq (zeroRightExtension_scalar_left hac hcb ho hb hc hn (toBaseGraph V u) h0))

theorem weightedZeroRightExtension_gradient_left (L : Weight (slab a c B)) :
    gradientMap W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0) =ᵐ[L.measure] (fun _ => 0) :=
  (gradient_fromBase_subset W L (slab_mono le_rfl hcb.le) _).trans
    (L.absolutelyContinuous.ae_eq (zeroRightExtension_gradient_left hac hcb ho hb hc hn (toBaseGraph V u) h0))

theorem restrict_weightedZeroRightExtension :
    restrictTo W V (slab_mono hac.le le_rfl)
      (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0) = u := by
  apply WeightedSobolev.scalarMap_injective V (slab_open ho)
  exact Lp.ext ((restrictTo_scalar W V (slab_mono hac.le le_rfl) _).trans
    (weightedZeroRightExtension_scalar_right hac hcb ho hb hc hn W V u h0))

end HotSpots.Cylinder
