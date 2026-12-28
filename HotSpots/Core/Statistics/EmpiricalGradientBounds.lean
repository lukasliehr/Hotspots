import HotSpots.Core.Statistics.EmpiricalDerivatives

/-! Sharp dimension bounds for gradients of the actual empirical averages. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators ContDiff

namespace HotSpots.Empirical

variable {n : ℕ}

theorem gradient_bound {ψ : ℝ → ℝ} {y : Space n} (hn : 0 < n)
    (hψ : ∀ i, DifferentiableAt ℝ ψ (y i)) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ i, |deriv ψ (y i)| ≤ L) : ‖gradient (average ψ) y‖ ≤ L / Real.sqrt n := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hL (Real.sqrt_nonneg _))).mp
  rw [div_pow, Real.sq_sqrt hnr.le, EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin n, (L / n) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [gradient_average_apply hψ]
      have h : |deriv ψ (y i) / n| ≤ L / n := by
        simpa only [abs_div, abs_of_pos hnr] using div_le_div_of_nonneg_right (hb i) hnr.le
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (div_nonneg hL hnr.le)).mpr h
    _ = (n : ℝ) * (L / n) ^ 2 := by simp
    _ = L ^ 2 / n := by field_simp

theorem gradient_growth_bound {ψ : ℝ → ℝ} {y : Space n}
    (hψ : ∀ i, DifferentiableAt ℝ ψ (y i)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, |deriv ψ (y i)| ≤ C * |y i|) :
    ‖gradient (average ψ) y‖ ≤ C * ‖y‖ / n := by
  have hnr : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc : 0 ≤ C / n := div_nonneg hC hnr
  have h : ‖gradient (average ψ) y‖ ≤ ‖(C / n) • y‖ := by
    apply Clipping.norm_le_of_abs_apply_le
    intro i
    rw [gradient_average_apply hψ]
    change |deriv ψ (y i) / n| ≤ |(C / n) * y i|
    rw [abs_div, abs_of_nonneg hnr, abs_mul, abs_of_nonneg hc]
    simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right (hb i) hnr
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, div_mul_eq_mul_div] using h

theorem gradient_ball_bound {ψ : ℝ → ℝ} {y : Space n} (hn : 0 < n)
    (hψ : ∀ i, DifferentiableAt ℝ ψ (y i)) {C R : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, |deriv ψ (y i)| ≤ C * |y i|) (hy : ‖y‖ ≤ R * Real.sqrt n) :
    ‖gradient (average ψ) y‖ ≤ C * R / Real.sqrt n := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr
  calc
    _ ≤ C * ‖y‖ / n := gradient_growth_bound hψ hC hb
    _ ≤ C * (R * Real.sqrt n) / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy hC) hnr.le
    _ = C * R / Real.sqrt n := by
      field_simp
      have he := congrArg (fun t : ℝ => C * R * t) (Real.sq_sqrt hnr.le)
      nlinarith

theorem square_gradient_bound {y : Space n} (hn : 0 < n) {R : ℝ}
    (hy : ‖y‖ ≤ R * Real.sqrt n) :
    ‖gradient (average (fun r : ℝ => r ^ 2)) y‖ ≤ 2 * R / Real.sqrt n := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id r).fun_pow 2
  apply gradient_ball_bound hn (fun i => (hd (y i)).differentiableAt) (by norm_num) _ hy
  intro i
  rw [(hd (y i)).deriv, abs_mul]
  norm_num

theorem excess_gradient_bound {y : Space n} (hn : 0 < n) {R : ℝ}
    (hy : ‖y‖ ≤ R * Real.sqrt n) :
    ‖gradient (average Clipping.excess) y‖ ≤ 2 * R / Real.sqrt n :=
  gradient_ball_bound hn (fun i => (Clipping.excess_hasDerivAt (y i)).differentiableAt)
    (by norm_num) (fun i => Clipping.excess_deriv_bound (y i)) hy

end HotSpots.Empirical
