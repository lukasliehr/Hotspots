import HotSpots.Regularity.Extension.SmoothSlabGluing
import HotSpots.Sobolev.Cylinder.SlabL2Gluing
import HotSpots.Regularity.Extension.SmoothWeakArray

/-! Matching smooth jets through order m-1 remove all boundary distributions
through order m. The resulting derivatives are the actual piecewise fields. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteSmoothGluing
open Cylinder
variable {n m : ℕ} {a c b : ℝ} {B : Set (Space n)}

def scalar (hac : a ≤ c) (hcb : c ≤ b) (ho : IsOpen B)
    (fL fR : SmoothWeakArray.Test (n + 1)) : WeakPartial.Scalar (slab a b B) :=
  (joinAt_memLp hac hcb ho (f0 := fun _ => 0) (test_memLp fL.smooth fL.compact)
    (test_memLp fR.smooth fR.compact)).toLp (joinAt c fL fR (fun _ => 0))

theorem scalar_ae (hac : a ≤ c) (hcb : c ≤ b) (ho : IsOpen B)
    (fL fR : SmoothWeakArray.Test (n + 1)) :
    scalar hac hcb ho fL fR =ᵐ[volume.restrict (slab a b B)] joinAt c fL fR (fun _ => 0) :=
  (joinAt_memLp hac hcb ho (f0 := fun _ => 0) (test_memLp fL.smooth fL.compact)
    (test_memLp fR.smooth fR.compact)).coeFn_toLp

def ambient (hac : a ≤ c) (hcb : c ≤ b) (ho : IsOpen B)
    (fL fR : WeakArray.Word (n + 1) m → SmoothWeakArray.Test (n + 1)) : WeakArray.Ambient (slab a b B) m :=
  WithLp.toLp 2 (fun w => scalar hac hcb ho (fL w) (fR w))

theorem ambient_mem (hac : a < c) (hcb : c < b)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (fL fR : WeakArray.Word (n + 1) m → SmoothWeakArray.Test (n + 1))
    (hL : ∀ w (hw : w.1.val < m) i x, fderiv ℝ (fL w) x (EuclideanSpace.single i 1) = fL (WeakArray.prepend i w hw) x)
    (hR : ∀ w (hw : w.1.val < m) i x, fderiv ℝ (fR w) x (EuclideanSpace.single i 1) = fR (WeakArray.prepend i w hw) x)
    (hmatch : ∀ w, w.1.val < m → ∀ y ∈ B, fL w (point n (c, y)) = fR w (point n (c, y))) :
    ambient hac.le hcb.le ho fL fR ∈ WeakArray.graph (slab a b B) m := by
  apply (WeakArray.mem_graph_iff _).mpr
  intro w hw i
  exact (smooth_join_weakPartial hac hcb ho hb hc hn (fL w) (fR w) (hmatch w hw)
    (EuclideanSpace.single i 1) (fL (WeakArray.prepend i w hw)) (fR (WeakArray.prepend i w hw))
    (hL w hw i) (hR w hw i)).congr (scalar_ae hac.le hcb.le ho (fL w) (fR w)).symm
      (scalar_ae hac.le hcb.le ho (fL (WeakArray.prepend i w hw)) (fR (WeakArray.prepend i w hw))).symm

end HotSpots.FiniteSmoothGluing
