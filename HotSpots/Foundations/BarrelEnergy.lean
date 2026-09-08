import HotSpots.Definitions

/-! The Euclidean energy decoupling inequality for the barrel pullback. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Barrel

theorem energy_decoupling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a v : E) (b : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hv : ‖v‖ ≤ ε) :
    ‖a - b • v‖ ^ 2 + b ^ 2 ≥ (1 - ε) * (‖a‖ ^ 2 + b ^ 2) := by
  have hcross : 2 * b * inner ℝ a v ≤ ε * (‖a‖ ^ 2 + b ^ 2) := by
    calc
      _ = 2 * (b * inner ℝ a v) := by ring
      _ ≤ 2 * |b * inner ℝ a v| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ = 2 * |b| * |inner ℝ a v| := by rw [abs_mul]; ring
      _ ≤ 2 * |b| * (‖a‖ * ‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a v) (by positivity)
      _ ≤ 2 * |b| * (‖a‖ * ε) := by gcongr
      _ = ε * (2 * |b| * ‖a‖) := by ring
      _ ≤ ε * (‖a‖ ^ 2 + b ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hε
        nlinarith [sq_nonneg (|b| - ‖a‖), sq_abs b]
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg ‖v‖)]

end HotSpots.Barrel
