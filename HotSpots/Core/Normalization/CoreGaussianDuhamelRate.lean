import HotSpots.Core.Normalization.CoreNormalizationRate

/-! Gaussian exceptional forcing remains negligible at the logarithmic heat time. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace HotSpots.CoreNormalization

def gaussianDuhamelRate (C c : ℝ) (n : ℕ) : ℝ :=
  heatTime n * (C * Real.exp (2 * heatTime n) * (6 * Real.exp (-c * n)))

theorem gaussianDuhamelRate_tendsto {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    Tendsto (gaussianDuhamelRate C c) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ 5 * Real.exp (-c * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 : ℕ) c hc).comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ => (12 * C) * ((n : ℝ) ^ 5 * Real.exp (-c * n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul (12 * C)
  apply squeeze_zero' _ _ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    unfold gaussianDuhamelRate heatTime
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have he : Real.exp (2 * heatTime n) = (n : ℝ) ^ 4 := by
      rw [show 2 * heatTime n = (4 : ℕ) * Real.log (n : ℝ) by unfold heatTime; norm_num; ring,
        Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hn)]
    unfold gaussianDuhamelRate
    rw [he]
    calc
      _ = (12 * C) * (Real.log (n : ℝ) * (n : ℝ) ^ 4 * Real.exp (-c * n)) := by unfold heatTime; ring
      _ ≤ (12 * C) * ((n : ℝ) * (n : ℝ) ^ 4 * Real.exp (-c * n)) := by
        gcongr
        exact Real.log_le_self (Nat.cast_nonneg n)
      _ = _ := by ring

end HotSpots.CoreNormalization
