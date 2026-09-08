import Mathlib

/-! Noncommutative telescoping and its uniform operator-norm bound. -/
noncomputable section
set_option autoImplicit false
open Finset

namespace HotSpots.OperatorLimit

/-- No commutation hypothesis is required. -/
theorem pow_difference {R : Type*} [Ring R] (A B : R) (N : ℕ) :
    A ^ N - B ^ N = ∑ k ∈ range N, A ^ (N - 1 - k) * (A - B) * B ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc
      A ^ (N + 1) - B ^ (N + 1) = A * (A ^ N - B ^ N) + (A - B) * B ^ N := by
        rw [pow_succ', pow_succ']
        noncomm_ring
      _ = A * (∑ k ∈ range N, A ^ (N - 1 - k) * (A - B) * B ^ k) + (A - B) * B ^ N := by rw [ih]
      _ = _ := by
        rw [sum_range_succ]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        have he : N - k = (N - 1 - k) + 1 := by have := mem_range.mp hk; omega
        rw [he, pow_succ']
        noncomm_ring

theorem powers_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) (N : ℕ) : ‖A ^ N‖ ≤ 1 := by
  induction N with
  | zero =>
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    simp
  | succ N ih =>
    rw [pow_succ']
    exact (norm_mul_le _ _).trans (by nlinarith [mul_le_mul hA ih (norm_nonneg (A ^ N)) zero_le_one])

theorem pow_difference_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hA : ∀ k : ℕ, ‖A ^ k‖ ≤ C) (hB : ∀ k : ℕ, ‖B ^ k‖ ≤ 1)
    (hAB : ‖A - B‖ ≤ a) (N : ℕ) : ‖A ^ N - B ^ N‖ ≤ (N : ℝ) * C * a := by
  rw [pow_difference]
  calc
    _ ≤ ∑ k ∈ range N, ‖A ^ (N - 1 - k) * (A - B) * B ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range N, C * a := by
      apply sum_le_sum
      intro k hk
      calc
        _ ≤ (‖A ^ (N - 1 - k)‖ * ‖A - B‖) * ‖B ^ k‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (C * a) * 1 := mul_le_mul
          (mul_le_mul (hA _) hAB (norm_nonneg _) hC) (hB k) (norm_nonneg _) (mul_nonneg hC ha)
        _ = _ := mul_one _
    _ = _ := by simp [mul_assoc]

end HotSpots.OperatorLimit
