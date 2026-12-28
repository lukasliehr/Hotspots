import HotSpots.Heat.Semigroup.SpectralHeatSemigroup
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The backward Euler multipliers lie in [0,1] and converge to the
exponential multiplier. The step count is n+1, so every step is positive. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Spectral

open Filter
open scoped Topology NNReal

def eulerFactor (μ : ℝ) (t : ℝ≥0) (n : ℕ) : ℝ :=
  ((1 + ((t : ℝ) / (n + 1)) * μ)⁻¹) ^ (n + 1)

theorem eulerFactor_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ≥0) (n : ℕ) :
    0 ≤ eulerFactor μ t n := by
  unfold eulerFactor
  positivity

theorem eulerFactor_le_one {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ≥0) (n : ℕ) :
    eulerFactor μ t n ≤ 1 := by
  have hden : 1 ≤ 1 + ((t : ℝ) / (n + 1)) * μ :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) hμ)
  apply pow_le_one₀ (by positivity : 0 ≤ (1 + ((t : ℝ) / (n + 1)) * μ)⁻¹)
  exact (inv_le_one₀ (by positivity)).mpr hden

theorem eulerFactor_abs_le_one {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ≥0) (n : ℕ) :
    |eulerFactor μ t n| ≤ 1 := by
  rw [abs_of_nonneg (eulerFactor_nonneg hμ t n)]
  exact eulerFactor_le_one hμ t n

theorem eulerFactor_tendsto (μ : ℝ) (t : ℝ≥0) :
    Tendsto (eulerFactor μ t) atTop (𝓝 (heatFactor μ t)) := by
  have h := ((Real.tendsto_one_add_div_pow_exp ((t : ℝ) * μ)).comp
    (tendsto_add_atTop_nat 1)).inv₀ (Real.exp_ne_zero _)
  have he : (Real.exp ((t : ℝ) * μ))⁻¹ = heatFactor μ t := by
    rw [← Real.exp_neg]
    unfold heatFactor
    congr 1
    ring
  rw [he] at h
  convert h using 1
  funext n
  simp only [eulerFactor, Function.comp_def, Nat.cast_add, Nat.cast_one, inv_pow]
  congr 3
  ring

end HotSpots.Spectral
