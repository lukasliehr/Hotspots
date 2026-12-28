import HotSpots.Spectrum.Forms.CylinderMixedTruncation

/-! Order and difference truncation at the actual entrance trace. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

theorem weightedTrace_nonnegative (right : Bool) (v : graph W)
    (hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x) :
    ∀ᵐ y ∂volume.restrict B, 0 ≤ weightedTrace hA ho hb hc hn W right v y := by
  have he : positivePart W (domain_open ho) (domain_bounded hb) (domain_convex hc)
      (domain_nonempty hA hn) v = v := by
    apply scalarMap_injective W (domain_open ho)
    apply Lp.ext
    filter_upwards [positivePart_scalar W (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) v, hv] with x hx hp
    rw [hx, max_eq_left hp]
  have ht := weightedTrace_positivePart hA ho hb hc hn W right v
  rw [he] at ht
  exact ht.mono fun _ h => h.symm ▸ le_max_right _ _

theorem positivePart_mem_of_trace_nonpositive (v : graph W)
    (hv : ∀ᵐ y ∂volume.restrict B, weightedTrace hA ho hb hc hn W false v y ≤ 0) :
    positivePart W (domain_open ho) (domain_bounded hb) (domain_convex hc)
      (domain_nonempty hA hn) v ∈ mixedSpace hA ho hb hc hn W := by
  apply (mem_mixedSpace hA ho hb hc hn W _).mpr
  apply Lp.ext
  filter_upwards [weightedTrace_positivePart hA ho hb hc hn W false v, hv,
    Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y he hy hz
  rw [he, max_eq_right hy, hz, Pi.zero_apply]

theorem positive_sub_mem_mixedSpace (u : mixedSpace hA ho hb hc hn W) (v : graph W)
    (hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x) :
    positivePart W (domain_open ho) (domain_bounded hb) (domain_convex hc)
      (domain_nonempty hA hn) (u.val - v) ∈ mixedSpace hA ho hb hc hn W := by
  apply positivePart_mem_of_trace_nonpositive hA ho hb hc hn W
  rw [map_sub, (mem_mixedSpace hA ho hb hc hn W u.val).mp u.property, zero_sub]
  filter_upwards [weightedTrace_nonnegative hA ho hb hc hn W false v hv,
    Lp.coeFn_neg (weightedTrace hA ho hb hc hn W false v)] with y hy he
  rw [he, Pi.neg_apply]
  exact neg_nonpos.mpr hy

end HotSpots.Cylinder
