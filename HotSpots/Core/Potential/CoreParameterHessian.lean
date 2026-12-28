import HotSpots.Core.Potential.SecondComposition
import Mathlib.Analysis.Calculus.Rademacher

/-! The actual core parameter has the stated second derivative bound almost everywhere. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff NNReal

namespace HotSpots.CoreParameter

variable {n : ℕ}

theorem fderiv_eq_scaled_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d b : ℝ) :
    fderiv ℝ (parameter (n := n) ψ β d b) = fun y =>
      (b - 2) • fderiv ℝ ((CoreCutoff.theta β d) ∘ CoreStatistics.statistics ψ) y := by
  funext y
  rw [(hasFDerivAt hψ β d b y).fderiv, fderiv_comp y
    ((CoreCutoff.contDiff β d).differentiable (by simp) _)
    ((CoreStatistics.contDiff hψ).differentiable one_ne_zero y)]

theorem second_hasFDerivAt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d b : ℝ)
    {y : Space n} (hS : DifferentiableAt ℝ (fderiv ℝ (CoreStatistics.statistics ψ)) y) :
    HasFDerivAt (fderiv ℝ (parameter ψ β d b))
      ((b - 2) • SecondComposition.secondMap (CoreStatistics.statistics ψ) (CoreCutoff.theta β d) y) y := by
  rw [fderiv_eq_scaled_comp hψ]
  have hg : ContDiff ℝ 2 (CoreCutoff.theta β d) := (CoreCutoff.boundedC2 β d).smooth
  exact (SecondComposition.hasFDerivAt_fderiv_comp
    ((CoreStatistics.contDiff hψ).differentiable one_ne_zero)
    hg hS).fun_const_smul (b - 2)

theorem second_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (β d : ℝ) {b : ℝ}
    (hb : 2 ≤ b) {LΘ HΘ Lf Mf : ℝ≥0}
    (hΘ₁ : ∀ p, ‖fderiv ℝ (CoreCutoff.theta β d) p‖ ≤ (LΘ : ℝ))
    (hΘ₂ : ∀ p, ‖fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d)) p‖ ≤ (HΘ : ℝ))
    (hf : ∀ r, |deriv ψ r| ≤ (Lf : ℝ)) (hff : ∀ r, |deriv (deriv ψ) r| ≤ (Mf : ℝ))
    (hn : 0 < n) {y : Space n} (hy : ‖y‖ ≤ 3 * Real.sqrt n)
    (hS : DifferentiableAt ℝ (fderiv ℝ (CoreStatistics.statistics ψ)) y) :
    ‖fderiv ℝ (fderiv ℝ (parameter ψ β d b)) y‖ ≤ secondConstant b LΘ HΘ Lf Mf / n := by
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hS₁ := CoreStatistics.fderiv_bound hψ₁ hf hn (by norm_num : (0 : ℝ) ≤ 3) hy
  rw [CoreStatistics.firstScale_three] at hS₁
  have hS₂ : ‖fderiv ℝ (fderiv ℝ (CoreStatistics.statistics ψ)) y‖ ≤ CoreStatistics.secondScale Mf / n :=
    norm_fderiv_le_of_lipschitz ℝ (CoreStatistics.fderiv_lipschitz hψ hff)
  have hS₁sq : ‖fderiv ℝ (CoreStatistics.statistics ψ) y‖ ^ 2 ≤
      (Real.sqrt (72 + (Lf : ℝ) ^ 2) / Real.sqrt n) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hS₁
  rw [(second_hasFDerivAt hψ₁ β d b hS).fderiv]
  change ‖(b - 2) • (SecondComposition.secondMap (CoreStatistics.statistics ψ)
    (CoreCutoff.theta β d) y : Space n →L[ℝ] Space n →L[ℝ] ℝ)‖ ≤ _
  refine (ContinuousLinearMap.opNorm_smul_le (b - 2) _).trans ?_
  rw [Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hb)]
  calc
    _ ≤ (b - 2) * (‖fderiv ℝ (CoreCutoff.theta β d) (CoreStatistics.statistics ψ y)‖ *
        ‖fderiv ℝ (fderiv ℝ (CoreStatistics.statistics ψ)) y‖ +
        ‖fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d)) (CoreStatistics.statistics ψ y)‖ *
          ‖fderiv ℝ (CoreStatistics.statistics ψ) y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (SecondComposition.secondMap_norm_le _ _ _) (sub_nonneg.mpr hb)
    _ ≤ (b - 2) * ((LΘ : ℝ) * (CoreStatistics.secondScale Mf / n) +
        (HΘ : ℝ) * (Real.sqrt (72 + (Lf : ℝ) ^ 2) / Real.sqrt n) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul (hΘ₁ _) hS₂
          (norm_nonneg (fderiv ℝ (fderiv ℝ (CoreStatistics.statistics ψ)) y)) LΘ.coe_nonneg)
          (mul_le_mul (hΘ₂ _) hS₁sq (sq_nonneg _) HΘ.coe_nonneg)) (sub_nonneg.mpr hb)
    _ = _ := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg n)]
      unfold secondConstant CoreStatistics.secondScale
      ring

theorem ae_second_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (β d : ℝ) {b : ℝ}
    (hb : 2 ≤ b) {LΘ HΘ Lf Mf : ℝ≥0}
    (hΘ₁ : ∀ p, ‖fderiv ℝ (CoreCutoff.theta β d) p‖ ≤ (LΘ : ℝ))
    (hΘ₂ : ∀ p, ‖fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d)) p‖ ≤ (HΘ : ℝ))
    (hf : ∀ r, |deriv ψ r| ≤ (Lf : ℝ)) (hff : ∀ r, |deriv (deriv ψ) r| ≤ (Mf : ℝ))
    (hn : 0 < n) : ∀ᵐ y : Space n ∂volume,
      DifferentiableAt ℝ (fderiv ℝ (parameter ψ β d b)) y ∧
        (‖y‖ ≤ 3 * Real.sqrt n →
          ‖fderiv ℝ (fderiv ℝ (parameter ψ β d b)) y‖ ≤ secondConstant b LΘ HΘ Lf Mf / n) := by
  have h := (CoreStatistics.fderiv_lipschitz (n := n) hψ hff).ae_differentiableAt (μ := volume)
  filter_upwards [h] with y hy
  exact ⟨(second_hasFDerivAt (hψ.of_le (by norm_num)) β d b hy).differentiableAt,
    fun hball => second_bound hψ β d hb hΘ₁ hΘ₂ hf hff hn hball hy⟩

end HotSpots.CoreParameter
