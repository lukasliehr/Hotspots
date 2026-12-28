import HotSpots.Sobolev.Calculus.SobolevLimit

/-! Nonnegative integral errors tending to zero admit a common almost-
everywhere convergent subsequence. This will be applied to section errors. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace HotSpots

theorem exists_subsequence_ae_of_nonnegative_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (ht : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun n => f (ns n) x) atTop (𝓝 0) := by
  let u : ℕ → Lp ℝ 1 μ := fun n => (hf n).toL1 (f n)
  have hnorm (n : ℕ) : ‖u n‖ = ∫ x, f n x ∂μ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toL1, hpos n] with x hx hp
    change ‖(hf n).toL1 (f n) x‖ = f n x
    rw [hx, Real.norm_of_nonneg hp]
  have hlim : Tendsto u atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero, hnorm] using ht
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, ae_all_iff.mpr (fun n => (hf n).coeFn_toL1),
    Lp.coeFn_zero ℝ 1 μ] with x hx hfx hz
  change Tendsto (fun n => (hf (ns n)).toL1 (f (ns n)) x) atTop (𝓝 ((0 : Lp ℝ 1 μ) x)) at hx
  simpa only [hfx, hz, Pi.zero_apply] using hx

end HotSpots
