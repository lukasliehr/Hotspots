import HotSpots.Wings.Confinement.WeightedSlabFiberGreen

/-! A common actual AC representative on each slab fiber, with both of the
constructed endpoint traces and the original axial weak derivative. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

theorem weightedSlab_sections {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B)
    (hn : B.Nonempty) (W : Weight (slab a b B)) (u : graph W) :
    ∀ᵐ y ∂volume.restrict B,
      RealLine.HasWeakDerivative (Ioo 0 (b - a))
        (fun t => scalarMap W u (point n (t + a, y)))
        (fun t => axial n (gradientMap W u (point n (t + a, y)))) ∧
      ∃ q : ℝ → ℝ, AbsolutelyContinuousOnInterval q 0 (b - a) ∧
        q =ᵐ[volume.restrict (Ioo 0 (b - a))] (fun t => scalarMap W u (point n (t + a, y))) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 (b - a)), HasDerivAt q (axial n (gradientMap W u (point n (t + a, y)))) t) ∧
        q 0 = weightedSlabTrace hab ho hb hc hn false W u y ∧
        q (b - a) = weightedSlabTrace hab ho hb hc hn true W u y := by
  let U := toCanonical a b B (toBaseGraph W u)
  have hA := sub_pos.mpr hab
  have hs : Sobolev.scalarMap (domain (b - a) B) U =ᵐ[volume.restrict (domain (b - a) B)]
      (fun z => scalarMap W u (z + shiftVector n a)) :=
    (toCanonical_scalar a b B (toBaseGraph W u)).trans
      (shift_congr_ae a b B (W.ae_iff.mp (scalar_toBaseGraph_ae W u)))
  have hg : Sobolev.gradientMap (domain (b - a) B) U =ᵐ[volume.restrict (domain (b - a) B)]
      (fun z => gradientMap W u (z + shiftVector n a)) :=
    (toCanonical_gradient a b B (toBaseGraph W u)).trans
      (shift_congr_ae a b B (W.ae_iff.mp (gradient_toBaseGraph_ae W u)))
  filter_upwards [weak_pair_sections hA ho hb hc hn (Sobolev.hasH1Gradient U),
    ae_section_eq_of_ae hs, ae_section_eq_of_ae hg,
    trace_ae hA ho hb hc hn false U, trace_ae hA ho hb hc hn true U]
    with y hy hsy hgy hleft hright
  have hs' : (fun t => Sobolev.scalarMap (domain (b - a) B) U (point n (t, y)))
      =ᵐ[volume.restrict (Ioo 0 (b - a))] (fun t => scalarMap W u (point n (t + a, y))) := by
    simpa only [point_add_shift] using hsy
  have hg' : (fun t => axial n (Sobolev.gradientMap (domain (b - a) B) U (point n (t, y))))
      =ᵐ[volume.restrict (Ioo 0 (b - a))] (fun t => axial n (gradientMap W u (point n (t + a, y)))) := by
    filter_upwards [hgy] with t ht
    simpa only [point_add_shift] using congrArg (axial n) ht
  let q := Interval.representative hA (sliceGraph (b - a) (Sobolev.scalarMap _ U) (Sobolev.gradientMap _ U) y)
  refine ⟨hy.congr hs' hg', q, Interval.representative_ac hA _,
    (sliceGraph_representative_ae hA hy).trans hs', ?_, ?_, ?_⟩
  · filter_upwards [sliceGraph_representative_hasDerivAt hA hy, hg'] with t ht he
    rwa [he] at ht
  · have he := traceValue_eq_representative hA false hy
    simp only [endpoint, Bool.false_eq_true, if_false] at he
    exact (hleft.trans he).symm
  · have he := traceValue_eq_representative hA true hy
    simp only [endpoint, if_true] at he
    exact (hright.trans he).symm

end HotSpots.Cylinder
