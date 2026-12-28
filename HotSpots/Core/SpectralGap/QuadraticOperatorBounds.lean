import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-! Elementary quadratic estimates used to bound the marginal Hessian. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots

variable {n : ℕ}

theorem operator_inner_lower (H : Space n →L[ℝ] Space n) {L : ℝ}
    (hL : ‖H‖ ≤ L) (v : Space n) : -L * ‖v‖ ^ 2 ≤ inner ℝ (H v) v := by
  have h : |inner ℝ (H v) v| ≤ L * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖H v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
        ((H.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v))) (norm_nonneg v)
      _ = _ := by ring
  nlinarith [(abs_le.mp h).1]

theorem inner_square_upper (g : Space n) {G : ℝ}
    (hG : ‖g‖ ≤ G) (v : Space n) : (inner ℝ g v) ^ 2 ≤ G ^ 2 * ‖v‖ ^ 2 := by
  have h : |inner ℝ g v| ≤ G * ‖v‖ :=
    (abs_real_inner_le_norm g v).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg v))
  calc
    _ = |inner ℝ g v| ^ 2 := (sq_abs _).symm
    _ ≤ (G * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by ring

end HotSpots
