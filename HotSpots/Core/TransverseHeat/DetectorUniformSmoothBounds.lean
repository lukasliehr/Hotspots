import HotSpots.Core.TransverseHeat.DetectorClippedSmooth

/-! Uniform scalar data for every clipped detector in the prescribed parameter range. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace HotSpots.Detector

theorem clipped_two_derivative_bounds (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C D E : ℝ, 0 < C ∧ 0 < D ∧ 0 < E ∧
      ∀ α ∈ Icc (0 : ℝ) 1,
        ContDiff ℝ 2 (clipped astar δ hδ α) ∧
        (∀ x, |clipped astar δ hδ α x| ≤ C) ∧
        (∀ x, |deriv (clipped astar δ hδ α) x| ≤ D) ∧
        (∀ x, |deriv (deriv (clipped astar δ hδ α)) x| ≤ E) := by
  obtain ⟨C, hC, hb⟩ := clipped_derivative_bounds astar hδ 0
  obtain ⟨D, hD, hd⟩ := clipped_derivative_bounds astar hδ 1
  obtain ⟨E, hE, he⟩ := clipped_derivative_bounds astar hδ 2
  refine ⟨C, D, E, hC, hD, hE, fun α hα => ?_⟩
  refine ⟨(clipped_contDiff astar hδ hα.1).of_le (by decide), ?_, ?_, ?_⟩
  · simpa only [iteratedDeriv_zero] using hb α hα
  · simpa only [iteratedDeriv_one] using hd α hα
  · simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using he α hα

end HotSpots.Detector
