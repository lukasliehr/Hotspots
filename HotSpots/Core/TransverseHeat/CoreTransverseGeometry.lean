import HotSpots.Core.TransverseHeat.CoreTransverseData
import HotSpots.Core.TransverseHeat.DetectorClippedSmooth

/-! Exact clipping identities and the radial deficit outside the actual cold set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Metric
open scoped BigOperators
namespace HotSpots.CoreTransverse
open CoreCold CoreStatistics

theorem norm_statistic {n : ℕ} (ψ : ℝ → ℝ) (y : Space n) :
    statistics ψ y 0 = ‖y‖ ^ 2 / n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [statistics, component, Matrix.cons_val_zero, Empirical.average, div_eq_mul_inv, mul_comm]

theorem excess_statistic {n : ℕ} (ψ : ℝ → ℝ) (y : Space n) :
    statistics ψ y 2 = Clipping.excessAverage y := by
  change (n : ℝ)⁻¹ * ∑ i, Clipping.excess (y i) = (∑ i, Clipping.excess (y i)) / n
  ring

theorem clipped_detector_statistic {n : ℕ} (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (y : Space n) :
    statistics (Detector.testFunction astar δ hδ) (Clipping.vector a y) 1 =
      Empirical.average (Detector.clipped astar δ hδ a) y := rfl

theorem ball_norm_sq_le {n : ℕ} (hn : 0 < n) {y : Space n}
    (hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) : ‖y‖ ^ 2 ≤ 4 * (n : ℝ) := by
  have hh := pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.mp hy) 2
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), show (2 : ℝ) ^ 2 = 4 by norm_num] using hh

theorem terminal_cold {n : ℕ} (hn : 0 < n) (ψ : ℝ → ℝ) (c : ℝ) {a d : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hd : 4 * a ^ 2 < d / 3)
    {y : Space n} (hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) :
    cold ψ c d (Clipping.vector a y) := by
  right; right
  rw [excess_statistic]
  apply (Clipping.terminal_excess_bound ha _ hd).le
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (ball_norm_sq_le hn hy)

theorem cold_or_deficit {n : ℕ} (hn : 0 < n) (ψ : ℝ → ℝ) (c d : ℝ) (y : Space n) :
    cold ψ c d y ∨ 2 * (n : ℝ) ≤ 4 * n - ‖y‖ ^ 2 := by
  by_cases h : 2 ≤ statistics ψ y 0
  · exact Or.inl (Or.inl h)
  · right
    rw [norm_statistic] at h
    have hh := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp (lt_of_not_ge h)
    linarith only [hh]

theorem clipped_cold_or_deficit {n : ℕ} (hn : 0 < n) (ψ : ℝ → ℝ) (c d : ℝ)
    {a : ℝ} (ha : a ∈ Icc (3 / 4 : ℝ) 1) (y : Space n) :
    cold ψ c d (Clipping.vector a y) ∨ 4 * (n : ℝ) / 9 ≤ 4 * n - ‖y‖ ^ 2 := by
  by_cases h : 2 ≤ statistics ψ (Clipping.vector a y) 0
  · exact Or.inl (Or.inl h)
  · right
    rw [norm_statistic] at h
    have hh := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp (lt_of_not_ge h)
    have hl := (Clipping.norm_bounds ⟨by linarith [ha.1], ha.2⟩ y).1
    have hs : (3 / 4 : ℝ) * ‖y‖ ≤ ‖Clipping.vector a y‖ :=
      (mul_le_mul_of_nonneg_right ha.1 (norm_nonneg y)).trans hl
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (norm_nonneg y)) hs 2
    nlinarith only [hh, hsq]

end HotSpots.CoreTransverse
