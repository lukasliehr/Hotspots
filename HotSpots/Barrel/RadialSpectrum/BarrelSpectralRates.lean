import HotSpots.Barrel.Angular.BarrelAngularThreshold

/-! The two quantitative radial factors have their exact asymptotic limits. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots.Barrel

theorem radial_energy_factor_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => 1 / (1 - a j)) atTop (𝓝 (1 : ℝ)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.sub ha)
    (by norm_num : (1 : ℝ) - 0 ≠ 0)
  change Tendsto (fun j => 1 / (1 - a j)) atTop (𝓝 (1 / (1 - 0) : ℝ)) at h
  simpa only [sub_zero, div_one] using h

theorem radial_variance_factor_tendsto (T : ℝ) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => 8 * T / ((p j : ℝ) * (1 - a j))) atTop (𝓝 (0 : ℝ)) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (8 * T)).comp hp).mul (radial_energy_factor_tendsto ha)
  simpa only [Function.comp_def, div_mul_div_comm, mul_one, zero_mul] using h

end HotSpots.Barrel
