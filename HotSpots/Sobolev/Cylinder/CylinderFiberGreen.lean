import HotSpots.Sobolev.Cylinder.CylinderTraceGreen

/-! A common full-measure set of fibers supports integration by parts for
every AC test. The test may therefore depend on the transverse point. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

theorem trace_all_fiber_green {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (u : Sobolev.graph (domain A B)) :
    ∀ᵐ y ∂volume.restrict B, ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ 0 A →
      (∫ x in Ioo 0 A, axial n (Sobolev.gradientMap (domain A B) u (point n (x, y))) * ψ x) =
        trace hA ho hb hc hn true u y * ψ A - trace hA ho hb hc hn false u y * ψ 0 -
          ∫ x in Ioo 0 A, Sobolev.scalarMap (domain A B) u (point n (x, y)) * deriv ψ x := by
  filter_upwards [weak_pair_sections hA ho hb hc hn (Sobolev.hasH1Gradient u),
    trace_ae hA ho hb hc hn false u, trace_ae hA ho hb hc hn true u] with y hy hl hr
  intro ψ hψ
  have hleft : trace hA ho hb hc hn false u y =
      Interval.representative hA (sliceGraph A (Sobolev.scalarMap (domain A B) u)
        (Sobolev.gradientMap (domain A B) u) y) 0 :=
    hl.trans (traceValue_eq_representative hA false hy)
  have hright : trace hA ho hb hc hn true u y =
      Interval.representative hA (sliceGraph A (Sobolev.scalarMap (domain A B) u)
        (Sobolev.gradientMap (domain A B) u) y) A :=
    hr.trans (traceValue_eq_representative hA true hy)
  rw [hleft, hright]
  exact RealLine.ac_green hA.le (Interval.representative_ac hA _)
    (sliceGraph_representative_ae hA hy)
    ((sliceGraph_representative_hasDerivAt hA hy).mono fun _ hx => hx.deriv) hψ

end HotSpots.Cylinder
