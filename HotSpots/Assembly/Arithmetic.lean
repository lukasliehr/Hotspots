import HotSpots.Definitions

/-! The elementary error, dimension, and time choices used in the final assembly. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Assembly

/-- Three strict one-third error losses remain inside the original error budget. -/
theorem three_thirds_error {η a b c L : ℝ} (_hη : 0 < η)
    (ha : L - η / 3 < a) (hb : a - η / 3 < b) (hc : b - η / 3 < c) :
    L - η < c := by
  linarith

/-- Natural subtraction supplies the remaining dimension after the fixed block. -/
theorem remaining_dimension {k p₀ d : ℕ} (h : k + p₀ ≤ d) :
    p₀ ≤ d - k ∧ k + (d - k) = d := by
  omega

/-- Explicit admissible times with the strict exponential margin needed by the final proof. -/
theorem exists_assembly_times {lam η : ℝ} (hlam_one : 1 < lam) (hlam_two : lam < 2)
    (hη : 0 < η) :
    ∃ T δ : ℝ,
      1 / 4 < T ∧ T < 1 / (2 * lam) ∧
      0 < δ ∧ δ < min T (1 / 4) ∧
      Real.sqrt (Real.exp 1) - η / 3 < Real.exp (lam * (T - δ)) := by
  let tStar : ℝ := 1 / (2 * lam)
  have hlam : 0 < lam := lt_trans zero_lt_one hlam_one
  have htStar : 1 / 4 < tStar := by
    dsimp [tStar]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (mul_pos (by norm_num) hlam)]
    nlinarith
  let M : ℝ := min ((tStar - 1 / 4) / 2)
    (min (1 / 8) (η / (6 * lam * Real.exp (1 / 2))))
  have hM : 0 < M := by
    dsimp [M]
    exact lt_min
      (div_pos (sub_pos.mpr htStar) (by norm_num))
      (lt_min (by norm_num) (div_pos hη (mul_pos (mul_pos (by norm_num) hlam)
        (Real.exp_pos _))))
  obtain ⟨q, hq0, hqM⟩ := exists_between hM
  have hq_t : q < (tStar - 1 / 4) / 2 :=
    lt_of_lt_of_le hqM (min_le_left _ _)
  have hq_eighth : q < 1 / 8 :=
    lt_of_lt_of_le hqM (min_le_right _ _ |>.trans (min_le_left _ _))
  have hq_exp : q < η / (6 * lam * Real.exp (1 / 2)) :=
    lt_of_lt_of_le hqM (min_le_right _ _ |>.trans (min_le_right _ _))
  refine ⟨tStar - q, q, ?_, ?_, hq0, ?_, ?_⟩
  · linarith
  · linarith
  · rw [lt_min_iff]
    constructor
    · linarith
    · linarith
  · have hx : 0 < 2 * lam * q := mul_pos (mul_pos (by norm_num) hlam) hq0
    have hexp : 1 - 2 * lam * q < Real.exp (-(2 * lam * q)) :=
      Real.one_sub_lt_exp_neg hx.ne'
    have hscaled := mul_lt_mul_of_pos_left hexp (Real.exp_pos (1 / 2))
    have herror : Real.exp (1 / 2) * (2 * lam * q) < η / 3 := by
      have hden : 0 < 6 * lam * Real.exp (1 / 2) :=
        mul_pos (mul_pos (by norm_num) hlam) (Real.exp_pos _)
      rw [lt_div_iff₀ hden] at hq_exp
      nlinarith [Real.exp_pos (1 / 2)]
    rw [← Real.exp_add] at hscaled
    rw [show (1 / 2 : ℝ) + -(2 * lam * q) = lam * ((tStar - q) - q) by
      dsimp [tStar]
      field_simp
      ring]
      at hscaled
    rw [← Real.exp_half] 
    nlinarith

end HotSpots.Assembly
