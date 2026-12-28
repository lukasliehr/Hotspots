import HotSpots.Regularity.BoundaryH2.L2RawEstimates

/-! Passage to limits in actual L2 pairings from squared integral errors. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Raw
variable {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : Filter ι}

theorem inner_toLp {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

theorem toLp_tendsto {f : ι → α → E} {F : α → E}
    (hf : ∀ i, MemLp (f i) 2 μ) (hF : MemLp F 2 μ)
    (ht : Tendsto (fun i => ∫ x, ‖f i x - F x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 (hF.toLp F)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he : Tendsto (fun i => ‖(hf i).toLp (f i) - hF.toLp F‖ ^ 2) l (𝓝 0) := by
    simpa only [Sobolev.norm_toLp_sub_sq] using ht
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using he.sqrt

theorem integral_inner_tendsto {f : ι → α → E} {F g : α → E}
    (hf : ∀ i, MemLp (f i) 2 μ) (hF : MemLp F 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun i => ∫ x, ‖f i x - F x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, inner ℝ (f i x) (g x) ∂μ) l (𝓝 (∫ x, inner ℝ (F x) (g x) ∂μ)) := by
  simpa only [inner_toLp] using Tendsto.inner (𝕜 := ℝ) (toLp_tendsto hf hF ht)
    (tendsto_const_nhds (x := hg.toLp g))

theorem integral_mul_tendsto {f : ι → α → ℝ} {F g : α → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hF : MemLp F 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun i => ∫ x, ‖f i x - F x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, f i x * g x ∂μ) l (𝓝 (∫ x, F x * g x ∂μ)) := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using integral_inner_tendsto hf hF hg ht

end HotSpots.L2Raw
