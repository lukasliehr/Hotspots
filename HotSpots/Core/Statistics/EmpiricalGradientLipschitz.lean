import HotSpots.Core.Statistics.EmpiricalDerivatives

/-! A Lipschitz scalar derivative gives the sharp global Lipschitz bound for the empirical gradient. -/

noncomputable section
set_option autoImplicit false
open Metric
open scoped NNReal

namespace HotSpots.Empirical

variable {n : ℕ}

theorem gradient_lipschitz {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) {L : ℝ≥0}
    (hL : LipschitzWith L (deriv ψ)) :
    LipschitzWith (L / n) (gradient (average (n := n) ψ)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hC : 0 ≤ (L : ℝ) / n := div_nonneg L.coe_nonneg hn
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have h : ‖gradient (average ψ) y - gradient (average ψ) z‖ ≤ ‖((L : ℝ) / n) • (y - z)‖ := by
    apply Clipping.norm_le_of_abs_apply_le
    intro i
    change |gradient (average ψ) y i - gradient (average ψ) z i| ≤
      |((L : ℝ) / n) * (y i - z i)|
    rw [gradient_average_apply (fun i => hψ (y i)), gradient_average_apply (fun i => hψ (z i)),
      ← sub_div, abs_div, abs_mul]
    rw [abs_of_nonneg hn, abs_of_nonneg hC]
    have hi : |deriv ψ (y i) - deriv ψ (z i)| ≤ (L : ℝ) * |y i - z i| := by
      simpa only [Real.dist_eq] using hL.dist_le_mul (y i) (z i)
    simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right hi hn
  simpa only [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC,
    NNReal.coe_div, NNReal.coe_natCast] using h

theorem excess_gradient_lipschitz :
    LipschitzWith (2 / (n : ℝ≥0)) (gradient (average (n := n) Clipping.excess)) :=
  gradient_lipschitz (fun r => (Clipping.excess_hasDerivAt r).differentiableAt)
    Clipping.excess_deriv_lipschitz

end HotSpots.Empirical
