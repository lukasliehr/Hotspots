import HotSpots.Sobolev.WeakGradient.WeakEnergyLowerLimit

/-! Strong L2 limits preserve means, pairings and squared norms under
uniformly converging measurable densities. Only an eventual bound is needed. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.DensityPerturbation

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
  {l : Filter ι} (r : ι → α → ℝ≥0) (hr : ∀ i, AEMeasurable (r i) μ)
  {δ : ι → ℝ} (hd : Tendsto δ l (𝓝 0))
  (hclose : ∀ᶠ i in l, 0 ≤ δ i ∧ ∀ᵐ x ∂μ, |(r i x : ℝ) - 1| ≤ δ i)

include hr hd hclose

theorem changing_mean [IsProbabilityMeasure μ]
    {f : ι → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun i => ∫ x, f i x ∂measure (μ := μ) (r i)) l (𝓝 (∫ x, u x ∂μ)) := by
  have he : Tendsto (fun i => (∫ x, f i x ∂measure (μ := μ) (r i)) - ∫ x, f i x ∂μ)
      l (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [hclose] with i hi
      exact mean_error (r i) (hr i) hi.1 hi.2 (f i)
    · simpa only [zero_mul] using hd.mul hf.norm
  have h := he.add (L2Estimates.mean_tendsto hf)
  simpa only [sub_add_cancel, zero_add] using h

theorem changing_pairing {f g : ι → Lp ℝ 2 μ} {u v : Lp ℝ 2 μ}
    (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun i => ∫ x, f i x * g i x ∂measure (μ := μ) (r i))
      l (𝓝 (∫ x, u x * v x ∂μ)) := by
  have he : Tendsto (fun i => (∫ x, f i x * g i x ∂measure (μ := μ) (r i)) -
      ∫ x, f i x * g i x ∂μ) l (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [hclose] with i hi
      exact pairing_error (r i) (hr i) hi.1 hi.2 (f i) (g i)
    · simpa only [zero_mul] using (hd.mul hf.norm).mul hg.norm
  have h := he.add (L2Estimates.pairing_tendsto hf hg)
  simpa only [sub_add_cancel, zero_add] using h

theorem changing_square {f : ι → Lp ℝ 2 μ} {u : Lp ℝ 2 μ}
    (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun i => ∫ x, f i x ^ 2 ∂measure (μ := μ) (r i))
      l (𝓝 (∫ x, u x ^ 2 ∂μ)) := by
  simpa only [pow_two] using changing_pairing r hr hd hclose hf hf

theorem changing_norm_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ι → Lp E 2 μ} {u : Lp E 2 μ} (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun i => ∫ x, ‖f i x‖ ^ 2 ∂measure (μ := μ) (r i))
      l (𝓝 (∫ x, ‖u x‖ ^ 2 ∂μ)) := by
  have he : Tendsto (fun i => (∫ x, ‖f i x‖ ^ 2 ∂measure (μ := μ) (r i)) - ‖f i‖ ^ 2)
      l (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [hclose] with i hi
      have h := integral_error (r i) (hr i) hi.1 hi.2 (Lp.memLp (f i)).norm.integrable_sq
      simpa only [Real.norm_of_nonneg (sq_nonneg _), ← BoundedWeight.l2_norm_sq_integral,
        Real.norm_eq_abs] using h
    · simpa only [zero_mul] using hd.mul (hf.norm.pow 2)
  have h := he.add (hf.norm.pow 2)
  simpa only [sub_add_cancel, zero_add, BoundedWeight.l2_norm_sq_integral] using h

end HotSpots.DensityPerturbation
