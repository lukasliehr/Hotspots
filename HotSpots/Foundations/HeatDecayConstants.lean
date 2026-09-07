import Mathlib

/-! Explicit constants for turning shifted smoothing/decay estimates into
the rescaled ground-complement and full heat estimates for t >= 1. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Spectral

theorem rescaled_difference {μ t z p : ℝ} :
    Real.exp (μ * t) * z - p = Real.exp (μ * t) * (z - Real.exp (-μ * t) * p) := by
  have he : Real.exp (μ * t) * Real.exp (-μ * t) = 1 := by
    rw [← Real.exp_add]
    have hz : μ * t + -μ * t = 0 := by ring
    rw [hz, Real.exp_zero]
  rw [mul_sub, ← mul_assoc, he, one_mul]

theorem shifted_heat_bounds {μ κ L γ C R t z p : ℝ}
    (ht : 1 ≤ t) (hval : μ ≤ L) (hgap : γ ≤ κ - μ) (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hfull : ‖z‖ ≤ C * Real.exp (-μ * (t - 1)) * R)
    (htail : ‖z - Real.exp (-μ * t) * p‖ ≤ C * Real.exp (-κ * (t - 1)) * R) :
    ‖Real.exp (μ * t) * z - p‖ ≤ (C * Real.exp (L + γ)) * Real.exp (-γ * t) * R ∧
      ‖z‖ ≤ (C * Real.exp (L + γ)) * Real.exp (-μ * t) * R := by
  have hexpTail : Real.exp (μ * t) * Real.exp (-κ * (t - 1)) ≤
      Real.exp (L + γ) * Real.exp (-γ * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hgap) (sub_nonneg.mpr ht)]
  have hexpFull : Real.exp (-μ * (t - 1)) ≤ Real.exp (L + γ) * Real.exp (-μ * t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  constructor
  · rw [rescaled_difference, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (μ * t) * (C * Real.exp (-κ * (t - 1)) * R) :=
        mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
      _ = C * (Real.exp (μ * t) * Real.exp (-κ * (t - 1))) * R := by ring
      _ ≤ C * (Real.exp (L + γ) * Real.exp (-γ * t)) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpTail hC) hR
      _ = _ := by ring
  · apply hfull.trans
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpFull hC) hR

end HotSpots.Spectral
