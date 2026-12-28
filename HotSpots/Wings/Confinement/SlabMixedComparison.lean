import HotSpots.Wings.Confinement.SlabTraceComposition
import HotSpots.Wings.Confinement.GaussianSlabGap

/-! Negative-part testing below the mixed gap, on the actual weighted graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

theorem slab_mixed_comparison {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (slab a b B))
    {ell lam : ℝ} (hlam : lam < ell)
    (hgap : ∀ v : graph W, weightedSlabTrace hab ho hb hc hn false W v = 0 →
      ell * ‖scalarMap W v‖ ^ 2 ≤ energy W v v)
    (u : graph W)
    (htrace : ∀ᵐ y ∂volume.restrict B, 0 ≤ weightedSlabTrace hab ho hb hc hn false W u y)
    (hweak : ∀ v : graph W, (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v z) →
      weightedSlabTrace hab ho hb hc hn false W v = 0 →
      0 ≤ energy W u v - lam * inner ℝ (scalarMap W u) (scalarMap W v)) :
    ∀ᵐ z ∂volume.restrict (slab a b B), 0 ≤ scalarMap W u z := by
  let v := negativePart W (slab_open ho) (slab_bounded hb)
    (slab_convex hc) (slab_nonempty hab hn) u
  have hv0 : weightedSlabTrace hab ho hb hc hn false W v = 0 :=
    weightedSlabTrace_negativePart_zero hab ho hb hc hn false W u htrace
  have hvpos : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v z :=
    negativePart_nonneg W (slab_open ho) (slab_bounded hb)
      (slab_convex hc) (slab_nonempty hab hn) u
  have htest := hweak v hvpos hv0
  have he : energy W u v = -energy W v v :=
    negativePart_energy W (slab_open ho) (slab_bounded hb)
      (slab_convex hc) (slab_nonempty hab hn) u
  have hi : inner ℝ (scalarMap W u) (scalarMap W v) = -‖scalarMap W v‖ ^ 2 :=
    negativePart_inner W (slab_open ho) (slab_bounded hb)
      (slab_convex hc) (slab_nonempty hab hn) u
  rw [he, hi] at htest
  have hsq : ‖scalarMap W v‖ ^ 2 = 0 := by
    nlinarith [hgap v hv0, sq_nonneg ‖scalarMap W v‖]
  exact W.ae_iff.mp (nonneg_of_negativePart_zero W (slab_open ho) (slab_bounded hb)
    (slab_convex hc) (slab_nonempty hab hn) u (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))

end HotSpots.Cylinder

namespace HotSpots.Wing

open Cylinder WeightedSobolev

theorem gaussian_slab_comparison {n : ℕ} {a b s ell lam : ℝ} {B : Set (Space n)}
    (hab : a < b) (hs : s ≤ a) (hell : 0 < ell) (hlam : lam < ell)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (r : Space n → ℝ) (hr : ∀ y ∈ B, 0 < r y ∧ r y ≤ 1)
    (W : Weight (slab a b B))
    (hW : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (slab a b B)] slabGaussianDensity ell s r)
    (u : graph W)
    (htrace : ∀ᵐ y ∂volume.restrict B, 0 ≤ weightedSlabTrace hab ho hb hc hn false W u y)
    (hweak : ∀ v : graph W, (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v z) →
      weightedSlabTrace hab ho hb hc hn false W v = 0 →
      0 ≤ energy W u v - lam * inner ℝ (scalarMap W u) (scalarMap W v)) :
    ∀ᵐ z ∂volume.restrict (slab a b B), 0 ≤ scalarMap W u z :=
  slab_mixed_comparison hab ho hb hc hn W hlam
    (gaussian_slab_gap hab hs hell ho hb hc hn r hr W hW) u htrace hweak

end HotSpots.Wing
