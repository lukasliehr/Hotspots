import HotSpots.Regularity.DifferenceQuotients.CoordinateBoxes
import HotSpots.Sobolev.Cylinder.WeakTranslation

/-! Positive normal translation leaves a genuine interior buffer around the
closed smaller half box, while keeping all sampled points in the original box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology

namespace HotSpots.Rectangles
variable {n : ℕ} {r R ε : ℝ}

theorem closure_box_coordinate {d : ℕ} (lo hi : Fin d → ℝ)
    {x : Space d} (hx : x ∈ closure (box lo hi)) (i : Fin d) : x i ∈ Icc (lo i) (hi i) := by
  have hc : IsClosed ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) ⁻¹' Icc (lo i) (hi i)) :=
    isClosed_Icc.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous
  have hs : box lo hi ⊆ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) ⁻¹' Icc (lo i) (hi i) :=
    fun y hy => Ioo_subset_Icc_self (hy i)
  exact (closure_minimal hs hc) hx

theorem halfBox_normal_buffer (hε : 0 < ε) (hsmall : r + 2 * ε < R)
    {x : Space (n + 1)} (hx : x ∈ closure (halfBox n r)) :
    closedBall x (ε / 2) ⊆ Translation.domain (ε • EuclideanSpace.single (Fin.last n) 1) (halfBox n R) := by
  intro y hy
  change ∀ i, (y + ε • EuclideanSpace.single (Fin.last n) 1 : Space (n + 1)) i ∈ Ioo (halfLower n R i) R
  intro i
  have hxi := closure_box_coordinate (halfLower n r) (fun _ => r) hx i
  have hdist : |y i - x i| ≤ ε / 2 := by
    exact (show |y i - x i| ≤ dist y x by simpa only [Real.dist_eq] using PiLp.dist_apply_le y x i).trans hy
  have habs := abs_le.mp hdist
  by_cases hi : i = Fin.last n
  · subst i
    rw [show halfLower n r (Fin.last n) = 0 by simp [halfLower]] at hxi
    rw [show halfLower n R (Fin.last n) = 0 by simp [halfLower]]
    have he : (y + ε • EuclideanSpace.single (Fin.last n) 1 : Space (n + 1)) (Fin.last n) = y (Fin.last n) + ε := by simp
    rw [he]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · simp only [halfLower, if_neg hi] at hxi ⊢
    have he : (y + ε • EuclideanSpace.single (Fin.last n) 1 : Space (n + 1)) i = y i := by simp [hi]
    rw [he]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

theorem halfBox_normal_shift (hε : 0 < ε) (hsmall : r + 2 * ε < R) :
    halfBox n r ⊆ Translation.domain (ε • EuclideanSpace.single (Fin.last n) 1) (halfBox n R) :=
  fun x hx => halfBox_normal_buffer hε hsmall (subset_closure hx) (mem_closedBall_self (half_pos hε).le)

end HotSpots.Rectangles
