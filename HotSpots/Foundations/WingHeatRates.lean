import HotSpots.Foundations.WingBoundaryHeatBound
import HotSpots.Foundations.WingInteriorHeatBound

/-! Explicit vanishing errors in the actual wing heat estimates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace HotSpots.Wing

def heatError (n : ℕ) (c Q T m : ℝ) : ℝ :=
  Q * (8 * c ^ 2 * (2 * Real.sqrt n) ^ 3 / m ^ 2) * Real.exp (12 * c) +
    4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m + 2 * ((n : ℝ) + 1) * T / m

theorem heatError_nonneg (n : ℕ) {c Q T m : ℝ} (hc : 0 ≤ c) (hQ : 0 ≤ Q)
    (hT : 0 ≤ T) (hm : 0 ≤ m) : 0 ≤ heatError n c Q T m := by
  unfold heatError
  positivity

theorem heatError_tendsto (n : ℕ) (c Q T : ℝ) :
    Tendsto (heatError n c Q T) atTop (𝓝 0) := by
  have hroot : Tendsto (fun m : ℝ => 4 * Q * c * (2 * Real.sqrt n) / Real.sqrt m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (4 * Q * c * (2 * Real.sqrt n))
  have hlinear : Tendsto (fun m : ℝ => 2 * ((n : ℝ) + 1) * T / m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun m : ℝ => m⁻¹) atTop (𝓝 0)).const_mul (2 * ((n : ℝ) + 1) * T)
  unfold heatError
  simpa only [add_zero] using
    ((profile_clipping_error_tendsto_real c (2 * Real.sqrt n) Q).add hroot).add hlinear

theorem interior_error_tendsto (n : ℕ) (c Q T : ℝ) :
    Tendsto (fun m : ℝ => Q * (8 * c ^ 2 * (2 * Real.sqrt n) ^ 3 / m ^ 2) * Real.exp (12 * c) +
      (4 * Q * c * (2 * Real.sqrt n) + 16 * ((n : ℝ) + 1) * T) / m) atTop (𝓝 0) := by
  have hlinear : Tendsto (fun m : ℝ => (4 * Q * c * (2 * Real.sqrt n) + 16 * ((n : ℝ) + 1) * T) / m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun m : ℝ => m⁻¹) atTop (𝓝 0)).const_mul
        (4 * Q * c * (2 * Real.sqrt n) + 16 * ((n : ℝ) + 1) * T)
  simpa only [add_zero] using (profile_clipping_error_tendsto_real c (2 * Real.sqrt n) Q).add hlinear

end HotSpots.Wing
