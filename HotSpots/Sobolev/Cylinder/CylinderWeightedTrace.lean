import HotSpots.Sobolev.Cylinder.CylinderTraceComposition
import HotSpots.Sobolev.Cylinder.CylinderTraceBoundary
import HotSpots.Sobolev.Cylinder.CylinderTraceGreen
import HotSpots.Core.Interval.WeightedGraphNormBound

/-! Endpoint traces on the actual equivalent weighted graph, including
their representative formulas, truncations and explicit density bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : WeightedSobolev.Weight (domain A B)) (right : Bool)

def weightedTrace : WeightedSobolev.graph W →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
  (trace hA ho hb hc hn right).comp (WeightedSobolev.toBaseGraph W)

theorem weightedTrace_ae (u : WeightedSobolev.graph W) :
    weightedTrace hA ho hb hc hn W right u =ᵐ[volume.restrict B]
      traceValue A right (WeightedSobolev.scalarMap W u) (WeightedSobolev.gradientMap W u) := by
  have he : Sobolev.scalarMap (domain A B) (WeightedSobolev.toBaseGraph W u) =ᵐ[volume.restrict (domain A B)]
      WeightedSobolev.scalarMap W u := W.toBase_ae ℝ (WeightedSobolev.scalarMap W u)
  exact (trace_ae hA ho hb hc hn right (WeightedSobolev.toBaseGraph W u)).trans
    (traceValue_congr_ae hA ho hb hc hn right (Sobolev.hasH1Gradient (WeightedSobolev.toBaseGraph W u))
      (WeightedSobolev.hasH1Gradient W u) he)

theorem weightedTrace_norm_le_of_bound {c : ℝ} (hcpos : 0 < c)
    (hw : ∀ᵐ z ∂volume.restrict (domain A B), c ≤ (W.density z : ℝ)) (u : WeightedSobolev.graph W) :
    ‖weightedTrace hA ho hb hc hn W right u‖ ≤
      (Real.sqrt (2 / A + 2 * A) * (Real.sqrt c)⁻¹) * ‖u‖ := by
  have h := (traceL2_norm_le hA ho hb hc hn right (WeightedSobolev.toBaseGraph W u)).trans
    (mul_le_mul_of_nonneg_left (WeightedSobolev.norm_toBaseGraph_le_of_bound W hcpos hw u)
      (Real.sqrt_nonneg _))
  change ‖traceL2 hA ho hb hc hn right (WeightedSobolev.toBaseGraph W u)‖ ≤ _
  simpa only [mul_assoc] using h

theorem weightedTrace_comp (u v : WeightedSobolev.graph W) {F : ℝ → ℝ} (hF : Continuous F)
    (he : WeightedSobolev.scalarMap W v =ᵐ[W.measure] (fun z => F (WeightedSobolev.scalarMap W u z))) :
    weightedTrace hA ho hb hc hn W right v =ᵐ[volume.restrict B]
      (fun y => F (weightedTrace hA ho hb hc hn W right u y)) := by
  have hraw := traceValue_comp_ae hA ho hb hc hn right (WeightedSobolev.hasH1Gradient W u)
    (WeightedSobolev.hasH1Gradient W v) hF (W.ae_iff.mp he)
  have hFtrace : (fun y => F (weightedTrace hA ho hb hc hn W right u y)) =ᵐ[volume.restrict B]
      (fun y => F (traceValue A right (WeightedSobolev.scalarMap W u) (WeightedSobolev.gradientMap W u) y)) :=
    (weightedTrace_ae hA ho hb hc hn W right u).mono fun _ hy => congrArg F hy
  exact (weightedTrace_ae hA ho hb hc hn W right v).trans (hraw.trans hFtrace.symm)

theorem weightedTrace_positivePart (u : WeightedSobolev.graph W) :
    weightedTrace hA ho hb hc hn W right (WeightedSobolev.positivePart W (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) u) =ᵐ[volume.restrict B]
      (fun y => max (weightedTrace hA ho hb hc hn W right u y) 0) :=
  weightedTrace_comp hA ho hb hc hn W right u _ (continuous_id.max continuous_const)
    (WeightedSobolev.positivePart_scalar W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u)

theorem weightedTrace_negativePart (u : WeightedSobolev.graph W) :
    weightedTrace hA ho hb hc hn W right (WeightedSobolev.negativePart W (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) u) =ᵐ[volume.restrict B]
      (fun y => max (-weightedTrace hA ho hb hc hn W right u y) 0) :=
  weightedTrace_comp hA ho hb hc hn W right u _ (continuous_id.neg.max continuous_const)
    (WeightedSobolev.negativePart_scalar W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u)

theorem weightedTrace_shiftedPositivePart (c : ℝ) (u : WeightedSobolev.graph W) :
    weightedTrace hA ho hb hc hn W right (WeightedSobolev.shiftedPositivePart W (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) c u) =ᵐ[volume.restrict B]
      (fun y => max (weightedTrace hA ho hb hc hn W right u y - c) 0) :=
  weightedTrace_comp hA ho hb hc hn W right u _ ((continuous_id.sub continuous_const).max continuous_const)
    (WeightedSobolev.shiftedPositivePart_scalar W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) c u)

theorem weightedTrace_of_continuous_rep (u : WeightedSobolev.graph W) {f : Space (n + 1) → ℝ}
    (hfc : ContinuousOn f (closure (domain A B))) (he : WeightedSobolev.scalarMap W u =ᵐ[W.measure] f) :
    weightedTrace hA ho hb hc hn W right u =ᵐ[volume.restrict B]
      (fun y => f (point n (endpoint A right, y))) :=
  trace_of_continuous_rep hA ho hb hc hn right (WeightedSobolev.toBaseGraph W u) hfc
    ((W.toBase_ae ℝ (WeightedSobolev.scalarMap W u)).trans (W.ae_iff.mp he))

theorem weightedTrace_constant_ae (u : WeightedSobolev.graph W) (c : ℝ)
    (he : WeightedSobolev.scalarMap W u =ᵐ[W.measure] (fun _ => c)) :
    weightedTrace hA ho hb hc hn W right u =ᵐ[volume.restrict B] (fun _ => c) :=
  weightedTrace_of_continuous_rep hA ho hb hc hn W right u continuousOn_const he

theorem weightedTrace_zero_of_supported (u : WeightedSobolev.graph W) {f : Space (n + 1) → ℝ}
    (hfc : Continuous f) (hs : tsupport f ⊆ domain A B)
    (he : WeightedSobolev.scalarMap W u =ᵐ[W.measure] f) : weightedTrace hA ho hb hc hn W right u = 0 :=
  trace_zero_of_supported hA ho hb hc hn right (WeightedSobolev.toBaseGraph W u) hfc hs
    ((W.toBase_ae ℝ (WeightedSobolev.scalarMap W u)).trans (W.ae_iff.mp he))

end HotSpots.Cylinder
