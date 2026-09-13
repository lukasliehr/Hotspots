import HotSpots.Foundations.ExponentialBlockSum

/-! Convergence from an explicit exponential remainder in a normed group. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace HotSpots

theorem exponential_approximation_tendsto {H : Type*} [NormedAddCommGroup H]
    (u : ℝ → H) (v : H) {κ A : ℝ} (hκ : 0 < κ)
    (herr : ∀ L : ℝ, 0 ≤ L → ‖v - u L‖ ≤ A * Real.exp (-κ * L)) :
    Tendsto u atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh : Tendsto (fun L : ℝ => Real.exp (-κ * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
  have hr := hh.const_mul A
  simp only [mul_zero] at hr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hr
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  rw [norm_sub_rev]
  exact herr L hL

end HotSpots
