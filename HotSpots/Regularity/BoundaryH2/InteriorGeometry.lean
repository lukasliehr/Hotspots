import HotSpots.Regularity.BoundaryH2.HalfSpaceGeometry
import HotSpots.Regularity.BoundaryH2.LocalRawDifferenceBounds

/-! Full boxes and translation invariance of the whole ambient space.
Every coordinate direction is available for the interior quotient test. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ}

abbrev interiorBox (n : ℕ) (R : ℝ) : Set (Space (n + 1)) := fullBox (n + 1) R
abbrev wholeSpace (n : ℕ) : Set (Space (n + 1)) := univ

theorem interiorBox_open (n : ℕ) (R : ℝ) : IsOpen (interiorBox n R) := box_open _ _
theorem interiorBox_convex (n : ℕ) (R : ℝ) : Convex ℝ (interiorBox n R) := box_convex _ _
theorem wholeSpace_open (n : ℕ) : IsOpen (wholeSpace n) := isOpen_univ
theorem interiorLower_antitone {r R : ℝ} (h : r ≤ R) (_ : Fin (n + 1)) : -R ≤ -r := neg_le_neg h

theorem interiorBox_eq_wholeSpace_inter {R : ℝ} (_hR : 0 < R) :
    interiorBox n R = wholeSpace n ∩ fullBox (n + 1) R := (univ_inter _).symm

theorem interiorBox_subset_wholeSpace {R : ℝ} (_hR : 0 < R) : interiorBox n R ⊆ wholeSpace n := subset_univ _

theorem wholeSpace_shift (a : Fin (n + 1)) (h : ℝ) :
    Translation.domain (h • EuclideanSpace.single a 1) (wholeSpace n) = wholeSpace n := rfl

theorem interiorBox_shift {r R h : ℝ} (_hr : 0 < r) (hsmall : r + |h| < R) (a : Fin (n + 1)) :
    interiorBox n r ⊆ Translation.domain (h • EuclideanSpace.single a 1) (interiorBox n R) :=
  fullBox_shift hsmall a

end HotSpots.Rectangles
