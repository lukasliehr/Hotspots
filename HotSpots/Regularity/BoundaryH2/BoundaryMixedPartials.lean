import HotSpots.Regularity.BoundaryH2.BoundaryTangentialPartials
import HotSpots.Regularity.BoundaryH2.WeakPartialReverse

/-! Every second weak derivative except the pure normal derivative, with
one constant for all solutions of the given elliptic equation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles
variable {n : ℕ} {r R : ℝ} {A : Coefficients n R}

def Solution.component (z : Solution A) (j : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  inner ℝ (EuclideanSpace.single j 1) (z.Du x)

theorem Solution.first_partial (z : Solution A) (hrR : r ≤ R) (j : Fin (n + 1)) :
    HasWeakPartial (halfBox n r) (EuclideanSpace.single j 1) z.u (z.component j) := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  apply ((z.weak.restrict hsub).weakPartial (EuclideanSpace.single j 1)).congr EventuallyEq.rfl
  exact Eventually.of_forall fun x => real_inner_comm _ _

theorem Coefficients.mixed_partials (A : Coefficients n R) (hr : 0 < r) (hrR : r < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Solution A, ∀ i j : Fin (n + 1),
      (i ≠ Fin.last n ∨ j ≠ Fin.last n) → ∃ g : Lp ℝ 2 (volume.restrict (halfBox n r)),
        HasWeakPartial (halfBox n r) (EuclideanSpace.single i 1) (z.component j) g ∧
          ‖g‖ ≤ K * z.sourceSize := by
  obtain ⟨K, hK, ht⟩ := A.tangential_partials hr hrR
  refine ⟨K, hK, ?_⟩
  intro z i j hij
  rcases hij with hi | hj
  · exact ht z i hi j
  · obtain ⟨g, hg, hgn⟩ := ht z j hj i
    exact ⟨g, (z.first_partial hrR.le j).reverse_mixed (z.first_partial hrR.le i) hg, hgn⟩

end HotSpots.BoundaryPDE
