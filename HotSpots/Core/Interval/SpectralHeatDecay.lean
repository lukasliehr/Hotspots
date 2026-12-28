import HotSpots.Heat.Semigroup.SpectralHeatSemigroup

/-! Spectral decay at the least eigenvalue and above the ground space,
with actual Hilbert-space projection and operators. -/

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace HotSpots.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem heatFactor_antitone (t : ℝ≥0) : Antitone (fun μ : ℝ => heatFactor μ t) := by
  intro μ ν h
  unfold heatFactor
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) t.coe_nonneg)

def groundProjection (b : HilbertBasis ℕ ℝ H) (f : H) : H := inner ℝ f (b 0) • b 0

theorem groundProjection_inner (b : HilbertBasis ℕ ℝ H) (f : H) (n : ℕ) :
    inner ℝ (groundProjection b f) (b n) = if n = 0 then inner ℝ f (b 0) else 0 := by
  unfold groundProjection
  rw [real_inner_smul_left]
  by_cases hn : n = 0
  · subst n
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, mul_one, if_pos rfl]
  · rw [b.orthonormal.inner_eq_zero (Ne.symm hn), mul_zero, if_neg hn]

theorem groundProjection_idem (b : HilbertBasis ℕ ℝ H) (f : H) :
    groundProjection b (groundProjection b f) = groundProjection b f := by
  unfold groundProjection
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, mul_one]

theorem groundProjection_norm_le (b : HilbertBasis ℕ ℝ H) (f : H) :
    ‖groundProjection b f‖ ≤ ‖f‖ := by
  rw [groundProjection, norm_smul, b.orthonormal.1 0, mul_one]
  simpa only [b.orthonormal.1 0, mul_one] using norm_inner_le_norm (𝕜 := ℝ) f (b 0)

theorem heat_groundProjection (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    (t : ℝ≥0) (f : H) :
    heat b μ hμ t (groundProjection b f) = heatFactor (μ 0) t • groundProjection b f := by
  rw [groundProjection, map_smul, heat_basis, smul_smul, smul_smul, mul_comm]

theorem heat_norm_le_of_lower_bound (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    {σ : ℝ} (hσ : ∀ n, σ ≤ μ n) (t : ℝ≥0) (f : H) :
    ‖heat b μ hμ t f‖ ≤ heatFactor σ t * ‖f‖ := by
  have hbound : ∀ n, |heatFactor (μ n) t| ≤ heatFactor σ t := by
    intro n
    rw [abs_of_pos (heatFactor_pos _ _)]
    exact heatFactor_antitone t (hσ n)
  have heq : heat b μ hμ t f =
      diagonal (fun n => heatFactor (μ n) t) (heatFactor σ t) (heatFactor_pos _ _).le hbound b f := by
    apply basis_ext b
    intro n
    rw [heat_inner, diagonal_inner]
  rw [heq]
  exact diagonal_norm_le _ _ _ _ b f

theorem heat_complement_norm_le (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    (hmono : Monotone μ) (t : ℝ≥0) (f : H) :
    ‖heat b μ hμ t (f - groundProjection b f)‖ ≤ heatFactor (μ 1) t * ‖f‖ := by
  let a : ℕ → ℝ := fun n => if n = 0 then 0 else heatFactor (μ n) t
  have hbound : ∀ n, |a n| ≤ heatFactor (μ 1) t := by
    intro n
    by_cases hn : n = 0
    · simp only [a, if_pos hn, abs_zero]
      exact (heatFactor_pos _ _).le
    · simp only [a, if_neg hn, abs_of_pos (heatFactor_pos _ _)]
      exact heatFactor_antitone t (hmono (by omega))
  have heq : heat b μ hμ t (f - groundProjection b f) =
      diagonal a (heatFactor (μ 1) t) (heatFactor_pos _ _).le hbound b f := by
    apply basis_ext b
    intro n
    rw [heat_inner, inner_sub_left, groundProjection_inner, diagonal_inner]
    by_cases hn : n = 0
    · subst n
      simp [a]
    · simp only [a, if_neg hn, sub_zero]
  rw [heq]
  exact diagonal_norm_le _ _ _ _ b f

end HotSpots.Spectral
