import HotSpots.Regularity.Elliptic.InteriorTangentSource
import HotSpots.Regularity.Elliptic.InteriorSmoothCoefficients
import HotSpots.Regularity.Elliptic.RawWeakOrderAlgebra

/-! The corresponding interior argument uses compact H1 tests and all
coordinate directions on the full box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.InteriorPDE
open Rectangles WeakArray
variable {n m : ℕ} {r R : ℝ} {A : Coefficients n R}

theorem Solution.tangentCorrection_order (z : Solution A) (hA : ContDiff ℝ ∞ A.matrix) (hrR : r ≤ R)
    (hu : ∀ j, RawOrder (interiorBox n r) m (z.component j)) (a i : Fin (n + 1)) :
    RawOrder (interiorBox n r) m (fun x => inner ℝ (EuclideanSpace.single i 1) (z.tangentCorrection a x)) := by
  have hsum := RawOrder.sum Finset.univ
    (fun j x => fderiv ℝ (A.entry i j) x (EuclideanSpace.single a 1) * z.component j x)
    (fun j _ => (hu j).smooth_mul (interiorBox_open n r) (interiorBox_bounded n r)
      (A.entry_direction_smooth hA i j (EuclideanSpace.single a 1)))
  apply hsum.congr
  filter_upwards [ae_restrict_mem (interiorBox_open n r).measurableSet] with x hx
  have hxR : x ∈ interiorBox n R := box_subset (interiorLower_antitone hrR) (fun _ => hrR) hx
  have he := L2Coordinates.coordinate_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
    (fderiv ℝ A.matrix x (EuclideanSpace.single a 1)) i (z.Du x)
  simp only [EuclideanSpace.basisFun_apply] at he
  simp only [Finset.sum_apply]
  rw [Solution.tangentCorrection, he]
  apply Finset.sum_congr rfl
  intro j _
  rw [A.entry_partial i j hxR]
  rfl

theorem Solution.tangentSource_order (z : Solution A) (hA : ContDiff ℝ ∞ A.matrix) (hrR : r ≤ R)
    (hu : ∀ j, RawOrder (interiorBox n r) m (z.component j))
    (hG : ∀ i, RawOrder (interiorBox n r) (m + 1) (z.sourceComponent i)) (a i : Fin (n + 1)) :
    RawOrder (interiorBox n r) m (fun x => inner ℝ (EuclideanSpace.single i 1) (z.tangentSource a x)) := by
  have hs := (hG i).partial (interiorBox_open n r) a (z.sourceComponent_weak hrR i a)
  apply (hs.sub (z.tangentCorrection_order hA hrR hu a i)).congr
  exact Eventually.of_forall fun x => by
    simp only [Pi.sub_apply, Solution.tangentSource, inner_sub_right, vectorPartial_coordinate, Solution.sourcePartial]

end HotSpots.InteriorPDE
