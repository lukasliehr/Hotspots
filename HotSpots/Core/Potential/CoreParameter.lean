import HotSpots.Core.Potential.CoreStatisticsBounds
import HotSpots.Core.Potential.CoreCutoff

/-! The actual core parameter and its exact range and first derivative bound. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff NNReal

namespace HotSpots.CoreParameter

variable {n : ℕ}

def parameter (ψ : ℝ → ℝ) (β d b : ℝ) (y : Space n) : ℝ :=
  2 + (b - 2) * CoreCutoff.theta β d (CoreStatistics.statistics ψ y)

theorem mem_Icc (ψ : ℝ → ℝ) (β d : ℝ) {b : ℝ} (hb : 2 ≤ b) (y : Space n) :
    parameter ψ β d b y ∈ Icc (2 : ℝ) b := by
  have h := CoreCutoff.mem_Icc β d (CoreStatistics.statistics ψ y)
  have h₀ := mul_nonneg (sub_nonneg.mpr hb) h.1
  have h₁ := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hb)
  constructor <;> unfold parameter <;> nlinarith

theorem contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d b : ℝ) :
    ContDiff ℝ 1 (parameter (n := n) ψ β d b) :=
  contDiff_const.add (contDiff_const.mul
    (((CoreCutoff.contDiff β d).of_le (by simp)).comp (CoreStatistics.contDiff hψ)))

theorem hasFDerivAt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d b : ℝ) (y : Space n) :
    HasFDerivAt (parameter ψ β d b)
      ((b - 2) • (fderiv ℝ (CoreCutoff.theta β d) (CoreStatistics.statistics ψ y)).comp
        (fderiv ℝ (CoreStatistics.statistics ψ) y)) y := by
  have h := (((CoreCutoff.contDiff β d).differentiable (by simp)
    (CoreStatistics.statistics ψ y)).hasFDerivAt).comp y
      (((CoreStatistics.contDiff hψ).differentiable one_ne_zero y).hasFDerivAt)
  unfold parameter
  simpa only [Function.comp_def, smul_eq_mul] using (h.fun_const_smul (b - 2)).const_add 2

def firstConstant (b : ℝ) (LΘ Lf : ℝ≥0) : ℝ :=
  (b - 2) * LΘ * Real.sqrt (72 + (Lf : ℝ) ^ 2)

def secondConstant (b : ℝ) (LΘ HΘ Lf Mf : ℝ≥0) : ℝ :=
  (b - 2) * ((HΘ : ℝ) * (72 + (Lf : ℝ) ^ 2) +
    (LΘ : ℝ) * Real.sqrt (8 + (Mf : ℝ) ^ 2))

theorem fderiv_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d : ℝ) {b : ℝ}
    (hb : 2 ≤ b) {LΘ Lf : ℝ≥0} (hΘ : ∀ p, ‖fderiv ℝ (CoreCutoff.theta β d) p‖ ≤ (LΘ : ℝ))
    (hf : ∀ r, |deriv ψ r| ≤ (Lf : ℝ)) (hn : 0 < n) {y : Space n}
    (hy : ‖y‖ ≤ 3 * Real.sqrt n) :
    ‖fderiv ℝ (parameter ψ β d b) y‖ ≤ firstConstant b LΘ Lf / Real.sqrt n := by
  rw [(hasFDerivAt hψ β d b y).fderiv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hb)]
  have hS := CoreStatistics.fderiv_bound hψ hf hn (by norm_num : (0 : ℝ) ≤ 3) hy
  rw [CoreStatistics.firstScale_three] at hS
  calc
    _ ≤ (b - 2) * (‖fderiv ℝ (CoreCutoff.theta β d) (CoreStatistics.statistics ψ y)‖ *
        ‖fderiv ℝ (CoreStatistics.statistics ψ) y‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (sub_nonneg.mpr hb)
    _ ≤ (b - 2) * ((LΘ : ℝ) * (Real.sqrt (72 + (Lf : ℝ) ^ 2) / Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hΘ _) hS (norm_nonneg _) LΘ.coe_nonneg)
        (sub_nonneg.mpr hb)
    _ = _ := by unfold firstConstant; ring

theorem gradient_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d : ℝ) {b : ℝ}
    (hb : 2 ≤ b) {LΘ Lf : ℝ≥0} (hΘ : ∀ p, ‖fderiv ℝ (CoreCutoff.theta β d) p‖ ≤ (LΘ : ℝ))
    (hf : ∀ r, |deriv ψ r| ≤ (Lf : ℝ)) (hn : 0 < n) {y : Space n}
    (hy : ‖y‖ ≤ 3 * Real.sqrt n) :
    ‖gradient (parameter ψ β d b) y‖ ≤ firstConstant b LΘ Lf / Real.sqrt n := by
  rw [norm_gradient_eq_fderiv]
  exact fderiv_bound hψ β d hb hΘ hf hn hy

end HotSpots.CoreParameter
