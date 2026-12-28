import HotSpots.Core.Potential.CoreStatisticLines

/-! Sharp first and second derivative bounds for the statistic map along every affine line. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff NNReal

namespace HotSpots.CoreStatistics

variable {n : ℕ}

theorem line_dist (y v : Space n) (t s : ℝ) :
    dist (line y v t) (line y v s) = dist t s * ‖v‖ := by
  simp only [dist_eq_norm, line, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]

theorem statistics_line_hasDerivAt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (y v : Space n) (t : ℝ) :
    HasDerivAt (fun s => statistics ψ (line y v s))
      (fderiv ℝ (statistics ψ) (line y v t) v) t :=
  (((contDiff hψ).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
    (line_hasDerivAt y v t)

theorem line_first_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {L : ℝ≥0}
    (hL : ∀ r, |deriv ψ r| ≤ (L : ℝ)) (hn : 0 < n) {y v : Space n} {t : ℝ}
    (hy : ‖line y v t‖ ≤ 3 * Real.sqrt n) :
    ‖deriv (fun s => statistics ψ (line y v s)) t‖ ≤
      Real.sqrt (72 + (L : ℝ) ^ 2) / Real.sqrt n * ‖v‖ := by
  rw [(statistics_line_hasDerivAt hψ y v t).deriv]
  have h := fderiv_bound hψ hL hn (by norm_num : (0 : ℝ) ≤ 3) hy
  rw [firstScale_three] at h
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg v))

theorem line_deriv_lipschitz {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) {M : ℝ≥0}
    (hM : ∀ r, |deriv (deriv ψ) r| ≤ (M : ℝ)) (y v : Space n) :
    LipschitzWith ⟨secondScale M / n * ‖v‖ ^ 2,
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)⟩
      (deriv (fun s => statistics ψ (line y v s))) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  rw [(statistics_line_hasDerivAt hψ₁ y v t).deriv,
    (statistics_line_hasDerivAt hψ₁ y v s).deriv, dist_eq_norm,
    ← sub_apply]
  have h := (fderiv_lipschitz (n := n) hψ hM).dist_le_mul (line y v t) (line y v s)
  rw [dist_eq_norm, line_dist] at h
  change ‖(fderiv ℝ (statistics ψ) (line y v t) -
    fderiv ℝ (statistics ψ) (line y v s)) v‖ ≤ secondScale M / n * ‖v‖ ^ 2 * dist t s
  calc
    _ ≤ ‖fderiv ℝ (statistics ψ) (line y v t) -
        fderiv ℝ (statistics ψ) (line y v s)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ ≤ (secondScale M / n * (dist t s * ‖v‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right h (norm_nonneg v)
    _ = _ := by ring

theorem line_second_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) {M : ℝ≥0}
    (hM : ∀ r, |deriv (deriv ψ) r| ≤ (M : ℝ)) (y v : Space n) (t : ℝ) :
    ‖deriv (deriv (fun s => statistics ψ (line y v s))) t‖ ≤
      secondScale M / n * ‖v‖ ^ 2 :=
  norm_deriv_le_of_lipschitz (line_deriv_lipschitz hψ hM y v)

theorem line_second_exists {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {y v : Space n} {t : ℝ}
    (ht : t ∉ badTimes y v) :
    DifferentiableAt ℝ (deriv (fun s => statistics ψ (line y v s))) t := by
  have h : ContDiffAt ℝ 1 (deriv (fun s => statistics ψ (line y v s))) t :=
    (line_contDiffAt hψ ht).derivWithin (by decide)
  exact h.differentiableAt one_ne_zero

end HotSpots.CoreStatistics
