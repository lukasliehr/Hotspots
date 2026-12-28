import HotSpots.Sobolev.Cylinder.CylinderTraceMap
import HotSpots.Sobolev.Cylinder.ShiftedGraphTruncation

/-! Traces commute with continuous scalar compositions whenever both
functions are actual weak pairs. This supplies all required truncations. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)
include hA ho hb hc hn

theorem traceValue_comp_ae {f g : Space (n + 1) → ℝ} {G H : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (domain A B) f G) (hg : HasH1Gradient (domain A B) g H)
    {F : ℝ → ℝ} (hF : Continuous F) (he : g =ᵐ[volume.restrict (domain A B)] (fun x => F (f x))) :
    traceValue A right g H =ᵐ[volume.restrict B] (fun y => F (traceValue A right f G y)) := by
  filter_upwards [weak_pair_sections hA ho hb hc hn hf, weak_pair_sections hA ho hb hc hn hg,
    ae_section_eq_of_ae he] with y hfy hgy hey
  have hcomp : (fun x => F (Interval.representative hA (sliceGraph A f G y) x)) =ᵐ[volume.restrict (Ioo 0 A)]
      (fun x => g (point n (x, y))) := by
    filter_upwards [sliceGraph_representative_ae hA hfy, hey] with x hx hgx
    rw [hx, ← hgx]
  have h := traceValue_eq_of_continuous hA right hgy
    (hF.comp_continuousOn (Interval.representative_continuous hA _)) hcomp
  rw [h, traceValue_eq_representative hA right hfy]
  rfl

theorem trace_comp (u v : Sobolev.graph (domain A B)) {F : ℝ → ℝ} (hF : Continuous F)
    (he : Sobolev.scalarMap (domain A B) v =ᵐ[volume.restrict (domain A B)]
      (fun x => F (Sobolev.scalarMap (domain A B) u x))) :
    trace hA ho hb hc hn right v =ᵐ[volume.restrict B]
      (fun y => F (trace hA ho hb hc hn right u y)) := by
  have hraw := traceValue_comp_ae hA ho hb hc hn right (Sobolev.hasH1Gradient u) (Sobolev.hasH1Gradient v) hF he
  have hFtrace : (fun y => F (trace hA ho hb hc hn right u y)) =ᵐ[volume.restrict B]
      (fun y => F (traceValue A right (Sobolev.scalarMap (domain A B) u)
        (Sobolev.gradientMap (domain A B) u) y)) :=
    (trace_ae hA ho hb hc hn right u).mono fun _ hy => congrArg F hy
  exact (trace_ae hA ho hb hc hn right v).trans (hraw.trans hFtrace.symm)

theorem trace_positivePart (u : Sobolev.graph (domain A B)) :
    trace hA ho hb hc hn right (Sobolev.positivePart (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) u) =ᵐ[volume.restrict B]
      (fun y => max (trace hA ho hb hc hn right u y) 0) :=
  trace_comp hA ho hb hc hn right u _ (continuous_id.max continuous_const)
    (Sobolev.positivePart_scalar (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u)

theorem trace_negativePart (u : Sobolev.graph (domain A B)) :
    trace hA ho hb hc hn right (Sobolev.negativePart (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) u) =ᵐ[volume.restrict B]
      (fun y => max (-trace hA ho hb hc hn right u y) 0) :=
  trace_comp hA ho hb hc hn right u _ (continuous_id.neg.max continuous_const)
    (Sobolev.negativePart_scalar (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u)

theorem trace_shiftedPositivePart (c : ℝ) (u : Sobolev.graph (domain A B)) :
    trace hA ho hb hc hn right (Sobolev.shiftedPositivePart (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) c u) =ᵐ[volume.restrict B]
      (fun y => max (trace hA ho hb hc hn right u y - c) 0) :=
  trace_comp hA ho hb hc hn right u _ ((continuous_id.sub continuous_const).max continuous_const)
    (Sobolev.shiftedPositivePart_scalar (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) c u)

end HotSpots.Cylinder
