import HotSpots.Sobolev.Cylinder.SlabGluing

/-! The full gluing criterion for two arbitrary weak pairs, allowing
arbitrary values of both piecewise components on the interface. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

def joinAt {n : ℕ} {E : Type*} (c : ℝ) (fL fR f0 : Space (n + 1) → E) (z : Space (n + 1)) : E :=
  if axial n z < c then fL z else if c < axial n z then fR z else f0 z

theorem joinAt_left_ae {n : ℕ} {E : Type*} {a c : ℝ} {B : Set (Space n)} (ho : IsOpen B)
    (fL fR f0 : Space (n + 1) → E) : joinAt c fL fR f0 =ᵐ[volume.restrict (slab a c B)] fL := by
  filter_upwards [ae_restrict_mem (slab_open ho).measurableSet] with z hz
  have hz' : axial n z < c := hz.1.2
  exact if_pos hz'

theorem joinAt_right_ae {n : ℕ} {E : Type*} {c b : ℝ} {B : Set (Space n)} (ho : IsOpen B)
    (fL fR f0 : Space (n + 1) → E) : joinAt c fL fR f0 =ᵐ[volume.restrict (slab c b B)] fR := by
  filter_upwards [ae_restrict_mem (slab_open ho).measurableSet] with z hz
  have hz' : c < axial n z := hz.1.1
  rw [joinAt, if_neg (not_lt_of_ge hz'.le), if_pos hz']

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a < c) (hcb : c < b)
  (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  {fL fR : Space (n + 1) → ℝ} {Gleft Gright : Space (n + 1) → Space (n + 1)}
  (hfL : HasH1Gradient (slab a c B) fL Gleft) (hfR : HasH1Gradient (slab c b B) fR Gright)

theorem joinAt_hasH1Gradient_iff (f0 : Space (n + 1) → ℝ) (G0 : Space (n + 1) → Space (n + 1)) :
    HasH1Gradient (slab a b B) (joinAt c fL fR f0) (joinAt c Gleft Gright G0) ↔
      slabTrace hac ho hb hc hn true (Sobolev.ofHasH1Gradient hfL) =
        slabTrace hcb ho hb hc hn false (Sobolev.ofHasH1Gradient hfR) := by
  have hl : HasH1Gradient (slab a c B) (joinAt c fL fR f0) (joinAt c Gleft Gright G0) :=
    hfL.congr (joinAt_left_ae ho fL fR f0).symm (joinAt_left_ae ho Gleft Gright G0).symm
  have hr : HasH1Gradient (slab c b B) (joinAt c fL fR f0) (joinAt c Gleft Gright G0) :=
    hfR.congr (joinAt_right_ae ho fL fR f0).symm (joinAt_right_ae ho Gleft Gright G0).symm
  have hleq : Sobolev.ofHasH1Gradient hl = Sobolev.ofHasH1Gradient hfL :=
    Sobolev.ofHasH1Gradient_congr hl hfL (joinAt_left_ae ho fL fR f0) (joinAt_left_ae ho Gleft Gright G0)
  have hreq : Sobolev.ofHasH1Gradient hr = Sobolev.ofHasH1Gradient hfR :=
    Sobolev.ofHasH1Gradient_congr hr hfR (joinAt_right_ae ho fL fR f0) (joinAt_right_ae ho Gleft Gright G0)
  have h := hasH1Gradient_glue_iff hac hcb ho hb hc hn hl hr
  rwa [hleq, hreq] at h

theorem joinAt_hasWeightedH1Gradient_iff (W : WeightedSobolev.Weight (slab a b B))
    (f0 : Space (n + 1) → ℝ) (G0 : Space (n + 1) → Space (n + 1)) :
    WeightedSobolev.HasWeightedH1Gradient W (joinAt c fL fR f0) (joinAt c Gleft Gright G0) ↔
      slabTrace hac ho hb hc hn true (Sobolev.ofHasH1Gradient hfL) =
        slabTrace hcb ho hb hc hn false (Sobolev.ofHasH1Gradient hfR) :=
  (WeightedSobolev.hasWeightedH1Gradient_iff W).trans
    (joinAt_hasH1Gradient_iff hac hcb ho hb hc hn hfL hfR f0 G0)

end HotSpots.Cylinder
