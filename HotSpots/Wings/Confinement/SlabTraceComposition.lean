import HotSpots.Sobolev.Cylinder.SlabTrace
import HotSpots.Heat.Semigroup.TruncationTests

/-! Continuous composition and order for the actual traces on arbitrary slabs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {a b : ℝ} {B : Set (Space n)} (hab : a < b) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)

theorem slabTrace_comp (u v : Sobolev.graph (slab a b B)) {F : ℝ → ℝ}
    (hF : Continuous F)
    (he : Sobolev.scalarMap (slab a b B) v =ᵐ[volume.restrict (slab a b B)]
      (fun z => F (Sobolev.scalarMap (slab a b B) u z))) :
    slabTrace hab ho hb hc hn right v =ᵐ[volume.restrict B]
      (fun y => F (slabTrace hab ho hb hc hn right u y)) := by
  apply trace_comp (sub_pos.mpr hab) ho hb hc hn right (toCanonical a b B u)
    (toCanonical a b B v) hF
  filter_upwards [toCanonical_scalar a b B v, toCanonical_scalar a b B u,
    shift_congr_ae a b B he] with z hv hu hez
  rw [hv, hez, hu]

theorem weightedSlabTrace_comp (W : WeightedSobolev.Weight (slab a b B))
    (u v : WeightedSobolev.graph W) {F : ℝ → ℝ} (hF : Continuous F)
    (he : WeightedSobolev.scalarMap W v =ᵐ[W.measure]
      (fun z => F (WeightedSobolev.scalarMap W u z))) :
    weightedSlabTrace hab ho hb hc hn right W v =ᵐ[volume.restrict B]
      (fun y => F (weightedSlabTrace hab ho hb hc hn right W u y)) := by
  apply slabTrace_comp hab ho hb hc hn right (WeightedSobolev.toBaseGraph W u)
    (WeightedSobolev.toBaseGraph W v) hF
  filter_upwards [W.ae_iff.mp (WeightedSobolev.scalar_toBaseGraph_ae W v),
    W.ae_iff.mp (WeightedSobolev.scalar_toBaseGraph_ae W u), W.ae_iff.mp he] with z hv hu hez
  rw [hv, hez, hu]

theorem weightedSlabTrace_negativePart (W : WeightedSobolev.Weight (slab a b B))
    (u : WeightedSobolev.graph W) :
    weightedSlabTrace hab ho hb hc hn right W
      (WeightedSobolev.negativePart W (slab_open ho) (slab_bounded hb)
        (slab_convex hc) (slab_nonempty hab hn) u) =ᵐ[volume.restrict B]
      (fun y => max (-weightedSlabTrace hab ho hb hc hn right W u y) 0) :=
  weightedSlabTrace_comp hab ho hb hc hn right W u _
    (continuous_id.neg.max continuous_const)
    (WeightedSobolev.negativePart_scalar W (slab_open ho) (slab_bounded hb)
      (slab_convex hc) (slab_nonempty hab hn) u)

theorem weightedSlabTrace_negativePart_zero (W : WeightedSobolev.Weight (slab a b B))
    (u : WeightedSobolev.graph W)
    (hu : ∀ᵐ y ∂volume.restrict B, 0 ≤ weightedSlabTrace hab ho hb hc hn right W u y) :
    weightedSlabTrace hab ho hb hc hn right W
      (WeightedSobolev.negativePart W (slab_open ho) (slab_bounded hb)
        (slab_convex hc) (slab_nonempty hab hn) u) = 0 := by
  apply Lp.ext
  filter_upwards [weightedSlabTrace_negativePart hab ho hb hc hn right W u, hu,
    Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y hy hpos hz
  rw [hy, max_eq_right (neg_nonpos.mpr hpos), hz, Pi.zero_apply]

theorem weightedSlabTrace_nonneg (W : WeightedSobolev.Weight (slab a b B))
    (u : WeightedSobolev.graph W)
    (hu : ∀ᵐ z ∂W.measure, 0 ≤ WeightedSobolev.scalarMap W u z) :
    ∀ᵐ y ∂volume.restrict B, 0 ≤ weightedSlabTrace hab ho hb hc hn right W u y := by
  have he : WeightedSobolev.scalarMap W u =ᵐ[W.measure]
      (fun z => max (WeightedSobolev.scalarMap W u z) 0) := by
    filter_upwards [hu] with z hz
    exact (max_eq_left hz).symm
  filter_upwards [weightedSlabTrace_comp hab ho hb hc hn right W u u
    (continuous_id.max continuous_const) he] with y hy
  rw [hy]
  exact le_max_right _ _

end HotSpots.Cylinder
