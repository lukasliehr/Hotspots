import HotSpots.Sobolev.Cylinder.SlabGraphRestriction

/-! Zero extension through an interior slab face, constructed by the proved
weak gluing theorem. Both components vanish on the added slab. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a < c) (hcb : c < b)
  (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (u : Sobolev.graph (slab c b B)) (h0 : slabTrace hcb ho hb hc hn false u = 0)

def zeroExtensionPair : matchingSlabs hac hcb ho hb hc hn :=
  ⟨WithLp.toLp 2 (0, u), by
    rw [mem_matchingSlabs]
    change slabTrace hac ho hb hc hn true 0 = slabTrace hcb ho hb hc hn false u
    rw [map_zero, h0]⟩

def zeroRightExtension : Sobolev.graph (slab a b B) :=
  glueSlabs hac hcb ho hb hc hn (zeroExtensionPair hac hcb ho hb hc hn u h0)

theorem zeroRightExtension_scalar_left :
    Sobolev.scalarMap _ (zeroRightExtension hac hcb ho hb hc hn u h0)
      =ᵐ[volume.restrict (slab a c B)] (fun _ => 0) := by
  have h := glueSlabs_scalar_left_ae hac hcb ho hb hc hn (zeroExtensionPair hac hcb ho hb hc hn u h0)
  change Sobolev.scalarMap _ (zeroRightExtension hac hcb ho hb hc hn u h0)
    =ᵐ[volume.restrict (slab a c B)] Sobolev.scalarMap _ 0 at h
  rw [map_zero] at h
  exact h.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (slab a c B)))

theorem zeroRightExtension_gradient_left :
    Sobolev.gradientMap _ (zeroRightExtension hac hcb ho hb hc hn u h0)
      =ᵐ[volume.restrict (slab a c B)] (fun _ => 0) := by
  have h := glueSlabs_gradient_left_ae hac hcb ho hb hc hn (zeroExtensionPair hac hcb ho hb hc hn u h0)
  change Sobolev.gradientMap _ (zeroRightExtension hac hcb ho hb hc hn u h0)
    =ᵐ[volume.restrict (slab a c B)] Sobolev.gradientMap _ 0 at h
  rw [map_zero] at h
  exact h.trans (Lp.coeFn_zero (Space (n + 1)) 2 (volume.restrict (slab a c B)))

theorem zeroRightExtension_scalar_right :
    Sobolev.scalarMap _ (zeroRightExtension hac hcb ho hb hc hn u h0)
      =ᵐ[volume.restrict (slab c b B)] Sobolev.scalarMap _ u :=
  glueSlabs_scalar_right_ae hac hcb ho hb hc hn (zeroExtensionPair hac hcb ho hb hc hn u h0)

theorem zeroRightExtension_gradient_right :
    Sobolev.gradientMap _ (zeroRightExtension hac hcb ho hb hc hn u h0)
      =ᵐ[volume.restrict (slab c b B)] Sobolev.gradientMap _ u :=
  glueSlabs_gradient_right_ae hac hcb ho hb hc hn (zeroExtensionPair hac hcb ho hb hc hn u h0)

theorem restrict_zeroRightExtension :
    Sobolev.restrict (slab_mono (a := c) (b := b) (c := a) (e := b) hac.le le_rfl)
      (zeroRightExtension hac hcb ho hb hc hn u h0) = u :=
  restrict_glueSlabs_right hac hcb ho hb hc hn (zeroExtensionPair hac hcb ho hb hc hn u h0)

include hac hcb ho hb hc hn h0 in
theorem zeroRightExtension_hasH1Gradient :
    HasH1Gradient (slab a b B)
      (joinAt c (fun _ => 0) (Sobolev.scalarMap _ u) (fun _ => 0))
      (joinAt c (fun _ => 0) (Sobolev.gradientMap _ u) (fun _ => 0)) := by
  apply (Sobolev.hasH1Gradient (zeroRightExtension hac hcb ho hb hc hn u h0)).congr
  · apply slab_ae_of_halves hac.le hcb.le
    · exact (zeroRightExtension_scalar_left hac hcb ho hb hc hn u h0).trans (joinAt_left_ae ho _ _ _).symm
    · exact (zeroRightExtension_scalar_right hac hcb ho hb hc hn u h0).trans (joinAt_right_ae ho _ _ _).symm
  · apply slab_ae_of_halves hac.le hcb.le
    · exact (zeroRightExtension_gradient_left hac hcb ho hb hc hn u h0).trans (joinAt_left_ae ho _ _ _).symm
    · exact (zeroRightExtension_gradient_right hac hcb ho hb hc hn u h0).trans (joinAt_right_ae ho _ _ _).symm

include hac in
theorem zero_extension_of_weak_pair {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (slab c b B) f G)
    (htrace : slabTrace hcb ho hb hc hn false (Sobolev.ofHasH1Gradient hf) = 0) :
    HasH1Gradient (slab a b B) (joinAt c (fun _ => 0) f (fun _ => 0))
      (joinAt c (fun _ => 0) G (fun _ => 0)) := by
  apply (zeroRightExtension_hasH1Gradient hac hcb ho hb hc hn (Sobolev.ofHasH1Gradient hf) htrace).congr
  · apply slab_ae_of_halves hac.le hcb.le
    · exact (joinAt_left_ae ho _ _ _).trans (joinAt_left_ae ho _ _ _).symm
    · exact (joinAt_right_ae ho _ _ _).trans
        ((Sobolev.scalar_ofHasH1Gradient hf).trans (joinAt_right_ae ho _ _ _).symm)
  · apply slab_ae_of_halves hac.le hcb.le
    · exact (joinAt_left_ae ho _ _ _).trans (joinAt_left_ae ho _ _ _).symm
    · exact (joinAt_right_ae ho _ _ _).trans
        ((Sobolev.gradient_ofHasH1Gradient hf).trans (joinAt_right_ae ho _ _ _).symm)

end HotSpots.Cylinder
