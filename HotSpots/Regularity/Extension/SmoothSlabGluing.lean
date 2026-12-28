import HotSpots.Sobolev.Cylinder.CylinderPiecewiseGluing
import HotSpots.Regularity.DifferenceQuotients.WeakPartial

/-! Matching ordinary smooth values remove the interface distribution. The
trace equality is derived from the proved continuous-representative formula. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Cylinder
variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)}

theorem smooth_join_weak (hac : a < c) (hcb : c < b)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (fL fR : Sobolev.Test (univ : Set (Space (n + 1))))
    (hmatch : ∀ y ∈ B, fL (point n (c, y)) = fR (point n (c, y))) :
    HasH1Gradient (slab a b B) (joinAt c fL fR (fun _ => 0))
      (joinAt c (gradient fL) (gradient fR) (fun _ => 0)) := by
  let hL := hasH1Gradient_test (K := slab a c B) fL.smooth fL.compact
  let hR := hasH1Gradient_test (K := slab c b B) fR.smooth fR.compact
  apply (joinAt_hasH1Gradient_iff hac hcb ho hb hc hn hL hR (fun _ => 0) (fun _ => 0)).mpr
  apply Lp.ext
  filter_upwards [slabTrace_of_continuous_rep hac ho hb hc hn true (Sobolev.ofHasH1Gradient hL)
      fL.smooth.continuous.continuousOn (Sobolev.scalar_ofHasH1Gradient hL),
    slabTrace_of_continuous_rep hcb ho hb hc hn false (Sobolev.ofHasH1Gradient hR)
      fR.smooth.continuous.continuousOn (Sobolev.scalar_ofHasH1Gradient hR), ae_restrict_mem ho.measurableSet]
      with y hyl hyr hy
  rw [hyl, hyr]
  exact hmatch y hy

theorem smooth_join_weakPartial (hac : a < c) (hcb : c < b)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (fL fR : Sobolev.Test (univ : Set (Space (n + 1))))
    (hmatch : ∀ y ∈ B, fL (point n (c, y)) = fR (point n (c, y)))
    (v : Space (n + 1)) (gL gR : Space (n + 1) → ℝ)
    (hL : ∀ x, fderiv ℝ fL x v = gL x) (hR : ∀ x, fderiv ℝ fR x v = gR x) :
    HasWeakPartial (slab a b B) v (joinAt c fL fR (fun _ => 0)) (joinAt c gL gR (fun _ => 0)) := by
  apply ((smooth_join_weak hac hcb ho hb hc hn fL fR hmatch).weakPartial v).congr EventuallyEq.rfl
  apply Eventually.of_forall
  intro x
  simp only [joinAt]
  split_ifs
  · rw [inner_gradient_left, hL]
  · rw [inner_gradient_left, hR]
  · simp

end HotSpots.Cylinder
