import HotSpots.Heat.Semigroup.SpectralHeatSemigroup

/-! # The sharp scalar energy multiplier bound -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Spectral

open scoped NNReal

def energyBound (t : ℝ≥0) : ℝ := (2 * Real.exp 1 * (t : ℝ))⁻¹

theorem energyBound_nonneg (t : ℝ≥0) : 0 ≤ energyBound t := by
  unfold energyBound
  positivity

theorem heatFactor_sq (μ : ℝ) (t : ℝ≥0) :
    (heatFactor μ t) ^ 2 = Real.exp (-(2 * μ * t)) := by
  rw [heatFactor, pow_two, ← Real.exp_add]
  congr 1
  ring

theorem heatFactor_sq_le_one {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ≥0) : (heatFactor μ t) ^ 2 ≤ 1 := by
  have hp := heatFactor_pos μ t
  have h1 := heatFactor_le_one hμ t
  nlinarith

theorem heatFactor_energy_le (μ : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    μ * (heatFactor μ t) ^ 2 ≤ energyBound t := by
  have ht' : 0 < (t : ℝ) := ht
  have hm := Real.mul_exp_neg_le_exp_neg_one (2 * μ * t)
  have hfrac : μ * (heatFactor μ t) ^ 2 ≤ Real.exp (-1) / (2 * t) := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) * t)).mpr
    rw [heatFactor_sq]
    nlinarith only [hm]
  calc
    _ ≤ _ := hfrac
    _ = energyBound t := by
      unfold energyBound
      simp only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev]
      ring

theorem heatFactor_form_le {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ≥0) (ht : 0 < t) :
    (1 + μ) * (heatFactor μ t) ^ 2 ≤ 1 + energyBound t := by
  have hs := heatFactor_sq_le_one hμ t
  have he := heatFactor_energy_le μ t ht
  nlinarith

end HotSpots.Spectral
