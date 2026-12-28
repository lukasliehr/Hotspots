import HotSpots.Sobolev.Cylinder.CylinderSlab
import HotSpots.Sobolev.Cylinder.CylinderWeightedTrace

/-! Bounded endpoint traces on arbitrary axial intervals, transported from
the constructed zero-based cylinder traces. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

def slabEndpoint (a b : ℝ) (right : Bool) : ℝ := if right then b else a

theorem endpoint_add_shift (a b : ℝ) (right : Bool) :
    endpoint (b - a) right + a = slabEndpoint a b right := by
  cases right <;> simp [endpoint, slabEndpoint]

variable {n : ℕ} {a b : ℝ} {B : Set (Space n)} (hab : a < b) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)

def slabTrace : Sobolev.graph (slab a b B) →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
  (trace (sub_pos.mpr hab) ho hb hc hn right).comp (toCanonical a b B).toContinuousLinearMap

theorem slabTrace_of_continuous_rep (u : Sobolev.graph (slab a b B))
    {f : Space (n + 1) → ℝ} (hfc : ContinuousOn f (closure (slab a b B)))
    (he : Sobolev.scalarMap (slab a b B) u =ᵐ[volume.restrict (slab a b B)] f) :
    slabTrace hab ho hb hc hn right u =ᵐ[volume.restrict B]
      (fun y => f (point n (slabEndpoint a b right, y))) := by
  have hrep : Sobolev.scalarMap (domain (b - a) B) (toCanonical a b B u) =ᵐ[volume.restrict (domain (b - a) B)]
      (fun z => f (z + shiftVector n a)) :=
    (toCanonical_scalar a b B u).trans (shift_congr_ae a b B he)
  have hcont : ContinuousOn (fun z => f (z + shiftVector n a)) (closure (domain (b - a) B)) :=
    hfc.comp (continuous_id.add_const _).continuousOn (fun _ hz => shift_mem_slab_closure a b B hz)
  have h := trace_of_continuous_rep (sub_pos.mpr hab) ho hb hc hn right (toCanonical a b B u) hcont hrep
  simpa only [slabTrace, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    point_add_shift, endpoint_add_shift] using h

theorem slabTrace_norm_le (u : Sobolev.graph (slab a b B)) :
    ‖slabTrace hab ho hb hc hn right u‖ ≤ Real.sqrt (2 / (b - a) + 2 * (b - a)) * ‖u‖ := by
  have h := traceL2_norm_le (sub_pos.mpr hab) ho hb hc hn right (toCanonical a b B u)
  change ‖slabTrace hab ho hb hc hn right u‖ ≤ _ at h
  simpa only [(toCanonical a b B).norm_map] using h

def weightedSlabTrace (W : WeightedSobolev.Weight (slab a b B)) :
    WeightedSobolev.graph W →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
  (slabTrace hab ho hb hc hn right).comp (WeightedSobolev.toBaseGraph W)

theorem weightedSlabTrace_of_continuous_rep (W : WeightedSobolev.Weight (slab a b B))
    (u : WeightedSobolev.graph W) {f : Space (n + 1) → ℝ}
    (hfc : ContinuousOn f (closure (slab a b B)))
    (he : WeightedSobolev.scalarMap W u =ᵐ[W.measure] f) :
    weightedSlabTrace hab ho hb hc hn right W u =ᵐ[volume.restrict B]
      (fun y => f (point n (slabEndpoint a b right, y))) :=
  slabTrace_of_continuous_rep hab ho hb hc hn right (WeightedSobolev.toBaseGraph W u) hfc
    ((W.toBase_ae ℝ (WeightedSobolev.scalarMap W u)).trans (W.ae_iff.mp he))

end HotSpots.Cylinder
