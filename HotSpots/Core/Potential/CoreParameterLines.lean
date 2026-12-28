import HotSpots.Core.Potential.CoreStatisticLineBounds
import HotSpots.Core.Potential.SecondCurveComposition

/-! The exact core-parameter bounds on every smooth piece of every affine line. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff NNReal

namespace HotSpots.CoreParameter

variable {n : ℕ}

theorem line_contDiffAt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (β d b : ℝ)
    {y v : Space n} {t : ℝ} (ht : t ∉ CoreStatistics.badTimes y v) :
    ContDiffAt ℝ ∞ (fun s => parameter ψ β d b (CoreStatistics.line y v s)) t := by
  unfold parameter
  exact contDiffAt_const.add (contDiffAt_const.mul
    ((CoreCutoff.contDiff β d).contDiffAt.comp t (CoreStatistics.line_contDiffAt hψ ht)))

theorem line_first_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d : ℝ) {b : ℝ}
    (hb : 2 ≤ b) {LΘ Lf : ℝ≥0}
    (hΘ : ∀ p, ‖fderiv ℝ (CoreCutoff.theta β d) p‖ ≤ (LΘ : ℝ))
    (hf : ∀ r, |deriv ψ r| ≤ (Lf : ℝ)) (hn : 0 < n) {y v : Space n} {t : ℝ}
    (hy : ‖CoreStatistics.line y v t‖ ≤ 3 * Real.sqrt n) :
    |deriv (fun s => parameter ψ β d b (CoreStatistics.line y v s)) t| ≤
      firstConstant b LΘ Lf / Real.sqrt n * ‖v‖ := by
  have h := (((contDiff hψ β d b).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
    (CoreStatistics.line_hasDerivAt y v t)
  simp only [Function.comp_def] at h
  rw [h.deriv, ← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (fderiv_bound hψ β d hb hΘ hf hn hy) (norm_nonneg v))

theorem line_deriv_eq_scaled_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (β d b : ℝ) (y v : Space n) :
    deriv (fun s => parameter ψ β d b (CoreStatistics.line y v s)) =
      fun t => (b - 2) * deriv ((CoreCutoff.theta β d) ∘
        (fun s => CoreStatistics.statistics ψ (CoreStatistics.line y v s))) t := by
  funext t
  have hq : Differentiable ℝ (fun s => CoreStatistics.statistics ψ (CoreStatistics.line y v s)) :=
    fun s => (CoreStatistics.statistics_line_hasDerivAt hψ y v s).differentiableAt
  have hc := (((CoreCutoff.boundedC2 β d).smooth.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt
    t (hq t).hasDerivAt
  have hd := (hc.const_mul (b - 2)).const_add 2
  rw [hc.deriv]
  exact hd.deriv

theorem line_second_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (β d : ℝ) {b : ℝ}
    (hb : 2 ≤ b) {LΘ HΘ Lf Mf : ℝ≥0}
    (hΘ₁ : ∀ p, ‖fderiv ℝ (CoreCutoff.theta β d) p‖ ≤ (LΘ : ℝ))
    (hΘ₂ : ∀ p, ‖fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d)) p‖ ≤ (HΘ : ℝ))
    (hf : ∀ r, |deriv ψ r| ≤ (Lf : ℝ)) (hff : ∀ r, |deriv (deriv ψ) r| ≤ (Mf : ℝ))
    (hn : 0 < n) {y v : Space n} {t : ℝ} (ht : t ∉ CoreStatistics.badTimes y v)
    (hy : ‖CoreStatistics.line y v t‖ ≤ 3 * Real.sqrt n) :
    DifferentiableAt ℝ (deriv (fun s => parameter ψ β d b (CoreStatistics.line y v s))) t ∧
      |deriv (deriv (fun s => parameter ψ β d b (CoreStatistics.line y v s))) t| ≤
        secondConstant b LΘ HΘ Lf Mf / n * ‖v‖ ^ 2 := by
  let q : ℝ → Space 3 := fun s => CoreStatistics.statistics ψ (CoreStatistics.line y v s)
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by decide)
  have hq : Differentiable ℝ q :=
    fun s => (CoreStatistics.statistics_line_hasDerivAt hψ₁ y v s).differentiableAt
  have hq' : DifferentiableAt ℝ (deriv q) t := CoreStatistics.line_second_exists hψ ht
  have hcomp := SecondComposition.hasDerivAt_deriv_comp hq (CoreCutoff.boundedC2 β d).smooth hq'
  have hs := hcomp.const_mul (b - 2)
  have he := line_deriv_eq_scaled_comp hψ₁ β d b y v
  change deriv (fun s => parameter ψ β d b (CoreStatistics.line y v s)) =
    (fun t => (b - 2) * deriv ((CoreCutoff.theta β d) ∘ q) t) at he
  rw [he]
  refine ⟨hs.differentiableAt, ?_⟩
  rw [hs.deriv, abs_mul, abs_of_nonneg (sub_nonneg.mpr hb)]
  have h₁ : ‖deriv q t‖ ≤ Real.sqrt (72 + (Lf : ℝ) ^ 2) / Real.sqrt n * ‖v‖ :=
    CoreStatistics.line_first_bound hψ₁ hf hn hy
  have h₂ : ‖deriv (deriv q) t‖ ≤ CoreStatistics.secondScale Mf / n * ‖v‖ ^ 2 :=
    CoreStatistics.line_second_bound hψ₂ hff y v t
  have hsq : ‖deriv q t‖ ^ 2 ≤ (Real.sqrt (72 + (Lf : ℝ) ^ 2) / Real.sqrt n * ‖v‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h₁
  have hnorm := SecondComposition.norm_second_deriv_comp_le hq (CoreCutoff.boundedC2 β d).smooth hq'
  rw [hcomp.deriv, Real.norm_eq_abs] at hnorm
  calc
    _ ≤ (b - 2) * (‖fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d)) (q t)‖ * ‖deriv q t‖ ^ 2 +
        ‖fderiv ℝ (CoreCutoff.theta β d) (q t)‖ * ‖deriv (deriv q) t‖) :=
      mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hb)
    _ ≤ (b - 2) * ((HΘ : ℝ) *
        (Real.sqrt (72 + (Lf : ℝ) ^ 2) / Real.sqrt n * ‖v‖) ^ 2 +
        (LΘ : ℝ) * (CoreStatistics.secondScale Mf / n * ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul (hΘ₂ _) hsq (sq_nonneg _) HΘ.coe_nonneg)
          (mul_le_mul (hΘ₁ _) h₂ (norm_nonneg (deriv (deriv q) t)) LΘ.coe_nonneg))
        (sub_nonneg.mpr hb)
    _ = _ := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg n)]
      unfold secondConstant CoreStatistics.secondScale
      ring

end HotSpots.CoreParameter
