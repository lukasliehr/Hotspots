import HotSpots.Core.Potential.CoreParameterHessian
import HotSpots.Core.Potential.BoundedLipschitzComposition

/-! The actual core parameter has a Lipschitz derivative on every bounded ball. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff NNReal

namespace HotSpots.CoreStatistics

variable {n : ℕ}

def firstLipschitz (R : ℝ) (L : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ⟨firstScale R L / Real.sqrt n, div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩

theorem lipschitzOn_closedBall {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {L : ℝ≥0}
    (hL : ∀ r, |deriv ψ r| ≤ (L : ℝ)) (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (firstLipschitz R L n) (statistics (n := n) ψ) (closedBall 0 (R * Real.sqrt n)) := by
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun y _ => (contDiff hψ).differentiable one_ne_zero y) _ (convex_closedBall 0 _)
  intro y hy
  have hb := fderiv_bound hψ hL hn hR (mem_closedBall_zero_iff.mp hy)
  exact_mod_cast hb

end HotSpots.CoreStatistics

namespace HotSpots.CoreParameter

variable {n : ℕ}

theorem fderiv_lipschitzOn_scaled_ball {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (β d b : ℝ) {Lf Mf : ℝ≥0}
    (hf : ∀ r, |deriv ψ r| ≤ (Lf : ℝ)) (hff : ∀ r, |deriv (deriv ψ) r| ≤ (Mf : ℝ))
    (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R) : ∃ K : ℝ≥0,
    LipschitzOnWith K (fderiv ℝ (parameter (n := n) ψ β d b)) (closedBall 0 (R * Real.sqrt n)) := by
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨_, CΘ, DΘ, _, hΘ, hDΘ⟩ := (CoreCutoff.boundedC2 β d).bounds
  let KS := CoreStatistics.firstLipschitz R Lf n
  let KD : ℝ≥0 := ⟨CoreStatistics.secondScale Mf / n,
    div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)⟩
  have hS := CoreStatistics.lipschitzOn_closedBall hψ₁ hf hn hR
  have hA : LipschitzOnWith (DΘ * KS)
      (fun y : Space n => fderiv ℝ (CoreCutoff.theta β d) (CoreStatistics.statistics ψ y))
      (closedBall 0 (R * Real.sqrt n)) := by
    have hDΘ' : LipschitzOnWith DΘ (fderiv ℝ (CoreCutoff.theta β d)) univ := hDΘ.lipschitzOnWith
    simpa only [Function.comp_def] using hDΘ'.comp hS (fun _ _ => mem_univ _)
  have hB : LipschitzOnWith KD (fderiv ℝ (CoreStatistics.statistics ψ))
      (closedBall 0 (R * Real.sqrt n)) := (CoreStatistics.fderiv_lipschitz hψ hff).lipschitzOnWith
  have hbA : ∀ y ∈ closedBall (0 : Space n) (R * Real.sqrt n),
      ‖fderiv ℝ (CoreCutoff.theta β d) (CoreStatistics.statistics ψ y)‖ ≤ (CΘ : ℝ) :=
    fun _ _ => norm_fderiv_le_of_lipschitz ℝ hΘ
  have hbB : ∀ y ∈ closedBall (0 : Space n) (R * Real.sqrt n),
      ‖fderiv ℝ (CoreStatistics.statistics ψ) y‖ ≤ (KS : ℝ) := by
    intro y hy
    exact CoreStatistics.fderiv_bound hψ₁ hf hn hR (mem_closedBall_zero_iff.mp hy)
  have hAB := lipschitzOn_clm_comp_of_bounded hA hB hbA hbB
  refine ⟨‖b - 2‖₊ * (CΘ * KD + KS * (DΘ * KS)), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  rw [(hasFDerivAt hψ₁ β d b y).fderiv, (hasFDerivAt hψ₁ β d b z).fderiv,
    dist_eq_norm, ← smul_sub, norm_smul]
  have hd := hAB.dist_le_mul y hy z hz
  rw [dist_eq_norm] at hd
  have h := mul_le_mul_of_nonneg_left hd (norm_nonneg (b - 2))
  simpa only [NNReal.coe_mul, NNReal.coe_add, coe_nnnorm, mul_assoc] using h

theorem c11_on_balls {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (β d b : ℝ) {Lf Mf : ℝ≥0}
    (hf : ∀ r, |deriv ψ r| ≤ (Lf : ℝ)) (hff : ∀ r, |deriv (deriv ψ) r| ≤ (Mf : ℝ))
    (hn : 0 < n) : ContDiff ℝ 1 (parameter (n := n) ψ β d b) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
        LipschitzOnWith K (fderiv ℝ (parameter (n := n) ψ β d b)) (closedBall 0 R) := by
  refine ⟨contDiff (hψ.of_le (by norm_num)) β d b, ?_⟩
  intro R hR
  obtain ⟨K, hK⟩ := fderiv_lipschitzOn_scaled_ball hψ β d b hf hff hn
    (div_nonneg hR (Real.sqrt_nonneg n))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
  rw [div_mul_cancel₀ R hs] at hK
  exact ⟨K, hK⟩

end HotSpots.CoreParameter
