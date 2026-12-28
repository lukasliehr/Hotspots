import HotSpots.Sobolev.Calculus.BoundedL2Composition
import HotSpots.Barrel.RadialSpectrum.L2VectorMultiplier

/-! Actual L2 convergence is preserved by fixed bounded scalar or vector
coefficients, and by addition. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Composition

variable {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : Filter ι}

theorem fixed_smul_error_tendsto {D : α → ℝ} {C : ℝ}
    (hD : AEStronglyMeasurable D μ) (hb : ∀ᵐ x ∂μ, ‖D x‖ ≤ C)
    {f : ι → α → E} {g : α → E} (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun i => ∫ x, ‖f i x - g x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖D x • f i x - D x • g x‖ ^ 2 ∂μ) l (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (g := fun i => C ^ 2 * ∫ x, ‖f i x - g x‖ ^ 2 ∂μ)
  · intro i
    rw [← integral_const_mul]
    apply integral_mono_ae ((bounded_smul_memLp hD (hf i) hb).sub (bounded_smul_memLp hD hg hb)).norm.integrable_sq
      (((hf i).sub hg).norm.integrable_sq.const_mul _)
    filter_upwards [hb] with x hx
    change ‖D x • f i x - D x • g x‖ ^ 2 ≤ C ^ 2 * ‖f i x - g x‖ ^ 2
    rw [← smul_sub, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
  · simpa only [mul_zero] using ht.const_mul (C ^ 2)

theorem fixed_vector_error_tendsto {D : α → E} {C : ℝ}
    (hD : AEStronglyMeasurable D μ) (hb : ∀ᵐ x ∂μ, ‖D x‖ ≤ C)
    {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun i => ∫ x, ‖f i x - g x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖f i x • D x - g x • D x‖ ^ 2 ∂μ) l (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (g := fun i => C ^ 2 * ∫ x, ‖f i x - g x‖ ^ 2 ∂μ)
  · intro i
    rw [← integral_const_mul]
    apply integral_mono_ae ((L2VectorMultiplier.memLp D hD hb (hf i)).sub
      (L2VectorMultiplier.memLp D hD hb hg)).norm.integrable_sq
      (((hf i).sub hg).norm.integrable_sq.const_mul _)
    filter_upwards [hb] with x hx
    change ‖f i x • D x - g x • D x‖ ^ 2 ≤ C ^ 2 * ‖f i x - g x‖ ^ 2
    rw [← sub_smul, norm_smul, mul_pow, mul_comm (‖f i x - g x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
  · simpa only [mul_zero] using ht.const_mul (C ^ 2)

omit [InnerProductSpace ℝ E] in
theorem add_error_tendsto {f g : ι → α → E} {F G : α → E}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (ht : Tendsto (fun i => ∫ x, ‖f i x - F x‖ ^ 2 ∂μ) l (𝓝 0))
    (hu : Tendsto (fun i => ∫ x, ‖g i x - G x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖(f i x + g i x) - (F x + G x)‖ ^ 2 ∂μ) l (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (g := fun i => 2 * (∫ x, ‖f i x - F x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖g i x - G x‖ ^ 2 ∂μ))
  · intro i
    have h₁ : Integrable (fun x => 2 * ‖f i x - F x‖ ^ 2) μ := ((hf i).sub hF).norm.integrable_sq.const_mul 2
    have h₂ : Integrable (fun x => 2 * ‖g i x - G x‖ ^ 2) μ := ((hg i).sub hG).norm.integrable_sq.const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
    apply integral_mono (((hf i).add (hg i)).sub (hF.add hG)).norm.integrable_sq (h₁.add h₂)
    intro x
    change ‖(f i x + g i x) - (F x + G x)‖ ^ 2 ≤ 2 * ‖f i x - F x‖ ^ 2 + 2 * ‖g i x - G x‖ ^ 2
    have he : (f i x + g i x) - (F x + G x) = (f i x - F x) + (g i x - G x) := by abel
    rw [he]
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i x - F x) (g i x - G x)) 2
    nlinarith [sq_nonneg (‖f i x - F x‖ - ‖g i x - G x‖)]
  · simpa only [mul_zero, zero_add] using (ht.const_mul 2).add (hu.const_mul 2)

end HotSpots.L2Composition
