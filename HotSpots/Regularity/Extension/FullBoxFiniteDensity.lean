import HotSpots.Regularity.Extension.FiniteSmoothPairs
import HotSpots.Regularity.Extension.HalfBoxNormalBuffer
import HotSpots.Regularity.DifferenceQuotients.RectangleDifferenceIdentity

/-! Smooth finite-order density on interior boxes, from the same explicit
interior mollification of every recorded derivative. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.Rectangles
variable {d m : ℕ} {r R : ℝ}

theorem fullBox_buffer (hrR : r < R) {x : Space d} (hx : x ∈ closure (fullBox d r)) :
    closedBall x ((R - r) / 2) ⊆ fullBox d R := by
  intro y hy i
  have hxi := closure_box_coordinate (fun _ => -r) (fun _ => r) hx i
  have hdist : |y i - x i| ≤ (R - r) / 2 :=
    (show |y i - x i| ≤ dist y x by simpa only [Real.dist_eq] using PiLp.dist_apply_le y x i).trans hy
  have ha := abs_le.mp hdist
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

theorem fullBox_finite_density (hrR : r < R) (u : WeakArray.graph (fullBox d R) m) :
    ∃ (hsub : fullBox d r ⊆ fullBox d R) (z : ℕ → WeakArray.graph (fullBox d r) m)
      (f : ℕ → Space d → ℝ),
      (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        WeakArray.scalarMap (fullBox d r) m (z j) =ᵐ[volume.restrict (fullBox d r)] f j) ∧
      Tendsto z atTop (𝓝 (WeakArray.restrict hsub u)) := by
  have hsub : fullBox d r ⊆ fullBox d R := by
    intro x hx i
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hc := WeakArray.restrict_mem_closure_smoothPairs (box_open _ _).measurableSet (box_bounded _ _)
    (box_open _ _).measurableSet hsub (by linarith : 0 < (R - r) / 2)
    (fun x hx => fullBox_buffer hrR (subset_closure hx)) u
  obtain ⟨z, f, hs, hz⟩ := WeakArray.exists_smooth_sequence hc
  exact ⟨hsub, z, f, hs, hz⟩

end HotSpots.Rectangles
