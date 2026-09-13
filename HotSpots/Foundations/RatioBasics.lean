import HotSpots.Foundations.FirstFrontierSigns
import HotSpots.Foundations.IntervalSourceSigns
import HotSpots.Foundations.CubeRatioOne

/-! Signed ratio basics for the exact original class in every positive dimension. -/
noncomputable section
set_option autoImplicit false
open Set
namespace HotSpots

theorem first_frontier_max_pos {d : ℕ} (hd : 0 < d) {D : Set (Space d)}
    (hD : IsBoundedConvexDomain D) {μ : ℝ} {f : Space d → ℝ}
    (hf : IsFirstNeumannEigenfunction D μ f) (hcont : ContinuousOn f (closure D)) :
    0 < maxOn (frontier D) f := by
  by_cases he : d = 1
  · subst d
    exact one_first_frontier_pos hD hf hcont
  · exact (Dirichlet.first_frontier_extrema hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
      (by omega) hf hcont).1

theorem source_ratio_basics {d : ℕ} (hd : 0 < d) {D : Set (Space d)}
    (hD : IsBoundedConvexDomain D) {μ : ℝ} {f : Space d → ℝ}
    (hf : IsFirstNeumannEigenfunction D μ f) (hcont : ContinuousOn f (closure D)) :
    0 < maxOn (frontier D) f ∧ 1 ≤ HS D f ∧
      (∃ x ∈ frontier D, f x = maxOn (frontier D) f) ∧
      (∃ x ∈ closure D, f x = maxOn (closure D) f) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hp := first_frontier_max_pos hd hD hf hcont
  obtain ⟨x, hx, he⟩ := StatementAudit.frontier_max_attained hD hcont
  refine ⟨hp, ?_, ⟨x, hx, he⟩, StatementAudit.closure_max_attained hD hcont⟩
  apply (le_div_iff₀ hp).mpr
  rw [one_mul, ← he]
  exact le_csSup (hD.2.2.1.isCompact_closure.image_of_continuousOn hcont).bddAbove
    ⟨x, frontier_subset_closure hx, rfl⟩

theorem convexHotSpotsRatios_ge_one {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr : r ∈ convexHotSpotsRatios d) : 1 ≤ r := by
  obtain ⟨D, μ, f, hD, hf, hcont, rfl⟩ := hr
  exact (source_ratio_basics hd hD hf hcont).2.1

theorem one_mem_convexHotSpotsRatios {d : ℕ} (hd : 0 < d) : 1 ∈ convexHotSpotsRatios d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact Cube.ratio_one_mem n

theorem convexHotSpotsRatios_nonempty {d : ℕ} (hd : 0 < d) :
    (convexHotSpotsRatios d).Nonempty := ⟨1, one_mem_convexHotSpotsRatios hd⟩

end HotSpots
