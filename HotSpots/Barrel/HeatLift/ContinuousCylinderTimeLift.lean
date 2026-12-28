import HotSpots.Barrel.HeatLift.LipschitzCylinderTimeLift

/-! Joint continuity and actual L2 integrability of continuous time
families evaluated on bounded cylinders. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Topology

namespace HotSpots.ProductCylinder
open Barrel WeightedSobolev
variable {k p : ℕ} {D A : Set (Space k)} {B : Set (Space p)}
  [CompactSpace (closure D)]

theorem timeLift_continuousOn {F : ℝ → C(closure D,ℝ)} {tau : Space p → ℝ}
    {I : Set ℝ} (hA : A ⊆ closure D) (hF : ContinuousOn F I)
    (ht : ContinuousOn tau B) (hmap : MapsTo tau B I) :
    ContinuousOn (timeLift (p := p) F tau) (domain A B) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hw : Continuous (fun z : domain A B => fiberMap k p z.val) :=
    (fiberMap k p).continuous.comp continuous_subtype_val
  have ht' : Continuous (fun z : domain A B => tau (fiberMap k p z.val)) :=
    ht.comp_continuous hw (fun z => z.property.2)
  have hF' : Continuous (fun z : domain A B => F (tau (fiberMap k p z.val))) :=
    hF.comp_continuous ht' (fun z => hmap z.property.2)
  have hx : Continuous (fun z : domain A B =>
      (⟨baseMap k p z.val,hA z.property.1⟩ : closure D)) :=
    ((baseMap k p).continuous.comp continuous_subtype_val).subtype_mk _
  have heval := continuous_eval.comp (hF'.prodMk hx)
  exact heval.congr (fun z => (closureExtend_apply _ (hA z.property.1)).symm)

theorem timeLift_memLp (ho : IsOpen A) (hb : Bornology.IsBounded A)
    (oB : IsOpen B) (bB : Bornology.IsBounded B)
    {F : ℝ → C(closure D,ℝ)} {tau : Space p → ℝ} {I : Set ℝ} {C : ℝ}
    (hA : A ⊆ closure D) (hF : ContinuousOn F I)
    (ht : ContinuousOn tau B) (hmap : MapsTo tau B I)
    (hbound : ∀ t ∈ I, ‖F t‖ ≤ C) :
    MemLp (timeLift (p := p) F tau) 2 (volume.restrict (domain A B)) := by
  let : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb bB).measure_lt_top (μ := volume)⟩
  apply MemLp.of_bound
    ((timeLift_continuousOn hA hF ht hmap).aestronglyMeasurable (domain_open ho oB).measurableSet) C
  filter_upwards [ae_restrict_mem (domain_open ho oB).measurableSet] with z hz
  change ‖closureExtend (F (tau (fiberMap k p z))) (baseMap k p z)‖ ≤ C
  rw [closureExtend_apply _ (show baseMap k p z ∈ closure D from hA hz.1)]
  exact ((F (tau (fiberMap k p z))).norm_coe_le_norm _).trans (hbound _ (hmap hz.2))

end HotSpots.ProductCylinder
