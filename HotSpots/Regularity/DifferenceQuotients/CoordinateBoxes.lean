import HotSpots.Regularity.DifferenceQuotients.CoordinateRectangles

/-! The literal centered boxes and half boxes in original Euclidean coordinates. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles

def fullBox (d : ℕ) (R : ℝ) : Set (Space d) := box (fun _ => -R) (fun _ => R)

def halfLower (n : ℕ) (R : ℝ) (i : Fin (n + 1)) : ℝ := if i = Fin.last n then 0 else -R

def halfBox (n : ℕ) (R : ℝ) : Set (Space (n + 1)) := box (halfLower n R) (fun _ => R)

theorem halfBox_mem (n : ℕ) (R : ℝ) (x : Space (n + 1)) :
    x ∈ halfBox n R ↔ (∀ i : Fin n, x i.castSucc ∈ Ioo (-R) R) ∧ x (Fin.last n) ∈ Ioo 0 R := by
  change (∀ i, x i ∈ Ioo (halfLower n R i) R) ↔ _
  rw [Fin.forall_fin_succ']
  simp [halfLower]

theorem halfLower_lt {n : ℕ} {R : ℝ} (hR : 0 < R) (i : Fin (n + 1)) : halfLower n R i < R := by
  unfold halfLower
  split_ifs <;> linarith

theorem halfLower_antitone {n : ℕ} {r R : ℝ} (hrR : r ≤ R) (i : Fin (n + 1)) :
    halfLower n R i ≤ halfLower n r i := by
  unfold halfLower
  split_ifs <;> linarith

theorem halfBox_open (n : ℕ) (R : ℝ) : IsOpen (halfBox n R) := box_open _ _

theorem halfBox_bounded (n : ℕ) (R : ℝ) : Bornology.IsBounded (halfBox n R) := box_bounded _ _

theorem halfBox_convex (n : ℕ) (R : ℝ) : Convex ℝ (halfBox n R) := box_convex _ _

theorem halfBox_nonempty {n : ℕ} {R : ℝ} (hR : 0 < R) : (halfBox n R).Nonempty :=
  box_nonempty (halfLower_lt hR)

end HotSpots.Rectangles
