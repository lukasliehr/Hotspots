import HotSpots.Foundations.SlabTransverseHeat
import HotSpots.Foundations.GaussianSlabGreen

/-! Exact pointwise intertwining of ordinary continuous heat on the full closed slab. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace HotSpots.SlabTransverse
open Cylinder WeightedSobolev
variable {n : ℕ} {a b : ℝ} {B : Set (Space n)}

theorem transverse_closure (z : closure (slab a b B)) : transverse n z.val ∈ closure B := by
  exact slab_transverse_mem_closure z.property

def closureProjection : C(closure (slab a b B), closure B) where
  toFun z := ⟨transverse n z.val, transverse_closure z⟩
  continuous_toFun := ((transverse n).continuous.comp continuous_subtype_val).subtype_mk _

def closureLift (f : C(closure B, ℝ)) : C(closure (slab a b B), ℝ) :=
  f.comp closureProjection

variable (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty) (hnDim : 0 < n)
  [CompactSpace (closure B)] [IsFiniteMeasure (volume.restrict B)]
  [CompactSpace (closure (slab a b B))] [IsFiniteMeasure (volume.restrict (slab a b B))]
local notation "V" => OrdinaryNeumann.weight B
local notation "W" => weight hab B
local notation "U" => OrdinaryNeumann.weight (slab a b B)

theorem ordinaryScalarLift_input (f : C(closure B, ℝ)) :
    ordinaryScalarLift hab (closureInput V ho hb f) =
      closureInput U (slab_open ho) (slab_bounded hb) (closureLift f) := by
  apply Lp.ext
  have hp := (transverse_preserving hab B).quasiMeasurePreserving.ae_eq (closureInput_ae V ho hb f)
  filter_upwards [ordinaryScalarLift_ae hab (closureInput V ho hb f),
    (U).ae_iff.mpr ((W).ae_iff.mp hp),
    closureInput_ae U (slab_open ho) (slab_bounded hb) (closureLift f),
    (U).ae_iff.mpr (ae_restrict_mem (slab_open ho).measurableSet)] with z hl hp hr hz
  dsimp only [Function.comp_apply] at hp
  rw [hl, hp, hr]
  have htrans : transverse n z ∈ closure B := transverse_closure ⟨z, subset_closure hz⟩
  rw [closureExtend_apply _ (subset_closure hz), closureExtend_apply _ htrans]
  rfl

local notation "HB" => continuousNeumannHeat V hnDim ho hb hc hn
  (OrdinaryNeumann.zero_lipschitz B) (OrdinaryNeumann.zero_convex ⟨hn, ho, hb, hc⟩)
  (OrdinaryNeumann.zero_density B)
local notation "HS" => continuousNeumannHeat U (Nat.succ_pos n) (slab_open ho) (slab_bounded hb)
  (slab_convex hc) (slab_nonempty hab hn) (OrdinaryNeumann.zero_lipschitz _)
  (OrdinaryNeumann.zero_convex ⟨slab_nonempty hab hn, slab_open ho, slab_bounded hb, slab_convex hc⟩)
  (OrdinaryNeumann.zero_density _)

theorem heat_closureLift (t : ℝ≥0) (f : C(closure B, ℝ)) :
    HS t (closureLift f) = closureLift (HB t f) := by
  apply closureInput_injective U (slab_open ho) (slab_bounded hb)
  rw [continuousNeumannHeat_input, ← ordinaryScalarLift_input hab ho hb,
    ← ordinary_heat_scalarLift hab ho hb hc hn hnDim,
    ← continuousNeumannHeat_input, ordinaryScalarLift_input hab ho hb]

end HotSpots.SlabTransverse
