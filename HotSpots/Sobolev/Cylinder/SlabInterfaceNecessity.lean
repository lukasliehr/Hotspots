import HotSpots.Sobolev.Cylinder.SlabTrace
import HotSpots.Sobolev.Cylinder.SobolevRestriction

/-! The restrictions of a full cylinder weak pair have matching interface
traces. Equality passes from smooth restrictions through the actual graph
closure and the bounded trace maps. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)}
  (hac : a < c) (hcb : c < b) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty)

theorem slab_interface_traces (u : Sobolev.graph (slab a b B)) :
    slabTrace hac ho hb hc hn true
      (Sobolev.restrict (slab_mono (a := a) (b := c) (c := a) (e := b) le_rfl hcb.le) u) =
    slabTrace hcb ho hb hc hn false
      (Sobolev.restrict (slab_mono (a := c) (b := b) (c := a) (e := b) hac.le le_rfl) u) := by
  let hleft : slab a c B ⊆ slab a b B := slab_mono le_rfl hcb.le
  let hright : slab c b B ⊆ slab a b B := slab_mono hac.le le_rfl
  let Tleft : Sobolev.graph (slab a b B) →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
    (slabTrace hac ho hb hc hn true).comp (Sobolev.restrict hleft)
  let Tright : Sobolev.graph (slab a b B) →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
    (slabTrace hcb ho hb hc hn false).comp (Sobolev.restrict hright)
  have heq : EqOn Tleft Tright (Sobolev.smoothPairs (slab a b B)) := by
    rintro v ⟨f, hf, hfs, hcompact, rfl⟩
    have hlrep : Sobolev.scalarMap (slab a c B) (Sobolev.restrict hleft (Sobolev.ofHasH1Gradient hf))
        =ᵐ[volume.restrict (slab a c B)] f :=
      (Sobolev.restrict_scalar hleft _).trans
        ((Sobolev.scalar_ofHasH1Gradient hf).filter_mono (ae_mono (Measure.restrict_mono hleft le_rfl)))
    have hrrep : Sobolev.scalarMap (slab c b B) (Sobolev.restrict hright (Sobolev.ofHasH1Gradient hf))
        =ᵐ[volume.restrict (slab c b B)] f :=
      (Sobolev.restrict_scalar hright _).trans
        ((Sobolev.scalar_ofHasH1Gradient hf).filter_mono (ae_mono (Measure.restrict_mono hright le_rfl)))
    apply Lp.ext
    have hl := slabTrace_of_continuous_rep hac ho hb hc hn true _ hfs.continuous.continuousOn hlrep
    have hr := slabTrace_of_continuous_rep hcb ho hb hc hn false _ hfs.continuous.continuousOn hrrep
    exact hl.trans hr.symm
  have heqcl : EqOn Tleft Tright (closure (Sobolev.smoothPairs (slab a b B))) :=
    heq.of_subset_closure Tleft.continuous.continuousOn Tright.continuous.continuousOn
      subset_closure (Subset.refl _)
  have hmem := Sobolev.ofHasH1Gradient_mem_closure_smoothPairs (slab_open ho) (slab_bounded hb)
    (slab_convex hc) (slab_nonempty (hac.trans hcb) hn) (Sobolev.hasH1Gradient u)
  have hu : Sobolev.ofHasH1Gradient (Sobolev.hasH1Gradient u) = u :=
    Sobolev.scalarMap_injective (slab_open ho) (Lp.ext (Sobolev.scalar_ofHasH1Gradient (Sobolev.hasH1Gradient u)))
  rw [hu] at hmem
  exact heqcl hmem

end HotSpots.Cylinder
