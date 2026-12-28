import HotSpots.Regularity.Extension.HalfBoxAxisSwap
import HotSpots.Sobolev.Approximation.MollificationCutoff
import HotSpots.Regularity.DifferenceQuotients.FiniteWeakCutoff

/-! Compact cutoffs equal to one near a closed smaller box, including its
physical flat face, and supported strictly inside the reflected neighborhood. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ContDiff

namespace HotSpots.Rectangles
variable {d n : ℕ} {a r R : ℝ}

theorem closure_halfBox_subset_extended (ha : a < 0) (hrR : r < R) :
    closure (halfBox n r) ⊆ extendedBox n a R := by
  intro x hx i
  have hi := closure_box_coordinate (halfLower n r) (fun _ => r) hx i
  change x i ∈ Ioo (if i = Fin.last n then a else -R) R
  by_cases he : i = Fin.last n
  · simp only [halfLower, if_pos he] at hi
    rw [if_pos he]
    exact ⟨ha.trans_le hi.1, hi.2.trans_lt hrR⟩
  · simp only [halfLower, if_neg he] at hi
    rw [if_neg he]
    exact ⟨by linarith [hi.1], hi.2.trans_lt hrR⟩

theorem closure_fullBox_subset (hrR : r < R) : closure (fullBox d r) ⊆ fullBox d R := by
  intro x hx i
  have hi := closure_box_coordinate (fun _ => -r) (fun _ => r) hx i
  exact ⟨by linarith [hi.1], hi.2.trans_lt hrR⟩

theorem exists_halfBox_cutoff (ha : a < 0) (hrR : r < R) :
    ∃ η : SmoothCutoff.Coefficient (n + 1), tsupport η ⊆ extendedBox n a R ∧
      ∀ x ∈ closure (halfBox n r), η x = 1 := by
  obtain ⟨f, hf, hfc, hfs, _, δ, hδ, hone⟩ := Mollification.exists_compact_cutoff
    (halfBox_bounded n r).isCompact_closure (box_open _ _) (box_bounded _ _)
    (closure_halfBox_subset_extended ha hrR)
  exact ⟨⟨f, hf, hfc, subset_univ _⟩, hfs, fun x hx => hone x (self_subset_cthickening (closure (halfBox n r)) hx)⟩

theorem exists_fullBox_cutoff (hrR : r < R) :
    ∃ η : SmoothCutoff.Coefficient d, tsupport η ⊆ fullBox d R ∧
      ∀ x ∈ closure (fullBox d r), η x = 1 := by
  obtain ⟨f, hf, hfc, hfs, _, δ, hδ, hone⟩ := Mollification.exists_compact_cutoff
    (box_bounded (fun _ : Fin d => -r) (fun _ => r)).isCompact_closure (box_open _ _) (box_bounded _ _)
    (closure_fullBox_subset (d := d) hrR)
  exact ⟨⟨f, hf, hfc, subset_univ _⟩, hfs, fun x hx => hone x (self_subset_cthickening (closure (fullBox d r)) hx)⟩

end HotSpots.Rectangles
