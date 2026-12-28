import HotSpots.Core.Potential.EuclideanAssembly
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! The actual three empirical statistics and their assembled derivative. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff NNReal BigOperators

namespace HotSpots.CoreStatistics

variable {n : ℕ}

def component (ψ : ℝ → ℝ) : Fin 3 → Space n → ℝ :=
  ![Empirical.average (fun r : ℝ => r ^ 2), Empirical.average ψ, Empirical.average Clipping.excess]

def statistics (ψ : ℝ → ℝ) (y : Space n) : Space 3 :=
  WithLp.toLp 2 (fun i => component ψ i y)

def rows (ψ : ℝ → ℝ) (y : Space n) : Fin 3 → Space n →L[ℝ] ℝ :=
  fun i => fderiv ℝ (component ψ i) y

theorem component_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (i : Fin 3) :
    ContDiff ℝ 1 (component (n := n) ψ i) := by
  fin_cases i
  · exact Empirical.average_contDiff (show ContDiff ℝ 1 (fun r : ℝ => r ^ 2) by fun_prop)
  · exact Empirical.average_contDiff hψ
  · exact Empirical.average_contDiff Clipping.excess_contDiff

theorem contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (statistics (n := n) ψ) := by
  unfold statistics
  exact PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun i => component_contDiff hψ i)

theorem hasFDerivAt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (y : Space n) :
    HasFDerivAt (statistics ψ) (EuclideanAssembly.assemble (rows ψ y)) y := by
  exact EuclideanAssembly.hasFDerivAt fun i =>
    ((component_contDiff hψ i).differentiable one_ne_zero y).hasFDerivAt

def rowConstants (M : ℝ≥0) : Fin 3 → ℝ≥0 := ![2, M, 2]

def secondScale (M : ℝ≥0) : ℝ := Real.sqrt (8 + (M : ℝ) ^ 2)

theorem row_constants_sq (M : ℝ≥0) :
    (∑ i : Fin 3, (rowConstants M i : ℝ) ^ 2) = 8 + (M : ℝ) ^ 2 := by
  norm_num [rowConstants, Fin.sum_univ_succ]
  ring

theorem rows_lipschitz {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) {M : ℝ≥0}
    (hM : ∀ r, |deriv (deriv ψ) r| ≤ (M : ℝ)) (i : Fin 3) :
    LipschitzWith (rowConstants M i / n) (fun y : Space n => rows ψ y i) := by
  fin_cases i
  · have hq : LipschitzWith 2 (deriv (fun r : ℝ => r ^ 2)) := by
      apply lipschitzWith_of_nnnorm_deriv_le
        (fun r => (Empirical.square_second_hasDerivAt r).differentiableAt)
      intro r
      rw [(Empirical.square_second_hasDerivAt r).deriv]
      norm_num
    exact lipschitz_fderiv_of_gradient (Empirical.gradient_lipschitz
      (fun r => (Empirical.square_hasDerivAt r).differentiableAt) hq)
  · have hd : LipschitzWith M (deriv ψ) :=
      lipschitzWith_of_nnnorm_deriv_le hψ.differentiable_deriv_two
        (fun r => by exact_mod_cast hM r)
    exact lipschitz_fderiv_of_gradient (Empirical.gradient_lipschitz
      (hψ.differentiable (by norm_num)) hd)
  · exact lipschitz_fderiv_of_gradient Empirical.excess_gradient_lipschitz

theorem fderiv_lipschitz {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) {M : ℝ≥0}
    (hM : ∀ r, |deriv (deriv ψ) r| ≤ (M : ℝ)) :
    LipschitzWith ⟨secondScale M / n, div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)⟩
      (fderiv ℝ (statistics (n := n) ψ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  rw [(hasFDerivAt hψ₁ y).fderiv, (hasFDerivAt hψ₁ z).fderiv, dist_eq_norm,
    ← EuclideanAssembly.assemble_sub]
  change ‖EuclideanAssembly.assemble (fun i => rows ψ y i - rows ψ z i)‖ ≤
    secondScale M / n * dist y z
  have hrows (i : Fin 3) : ‖rows ψ y i - rows ψ z i‖ ≤
      (rowConstants M i : ℝ) * (dist y z / n) := by
    have h := (rows_lipschitz hψ hM i).dist_le_mul y z
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_natCast, div_mul_eq_mul_div,
      mul_div_assoc] using h
  have h := EuclideanAssembly.norm_assemble_le_mul (fun i => (rowConstants M i).coe_nonneg)
    (div_nonneg dist_nonneg (Nat.cast_nonneg n)) hrows
  rw [row_constants_sq] at h
  simpa only [secondScale, div_mul_eq_mul_div, mul_div_assoc] using h

end HotSpots.CoreStatistics
