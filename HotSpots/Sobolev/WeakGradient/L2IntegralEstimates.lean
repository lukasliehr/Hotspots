import HotSpots.Sobolev.Compactness.FiniteMean

/-! Integral estimates and continuity for actual L2 representatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Estimates

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def normL2 (f : Lp E 2 μ) : Lp ℝ 2 μ :=
  (Lp.memLp f).norm.toLp (fun x => ‖f x‖)

omit [InnerProductSpace ℝ E] in
theorem normL2_ae (f : Lp E 2 μ) : normL2 f =ᵐ[μ] (fun x => ‖f x‖) :=
  (Lp.memLp f).norm.coeFn_toLp

theorem norm_normL2 (f : Lp E 2 μ) : ‖normL2 f‖ = ‖f‖ := by
  have he : ‖normL2 f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [normL2_ae f] with x hx
    rw [hx, norm_norm]
  nlinarith [norm_nonneg (normL2 f), norm_nonneg f]

theorem integral_norm_mul_le (f g : Lp E 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have hi : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = inner ℝ (normL2 f) (normL2 g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [normL2_ae f, normL2_ae g] with x hf hg
    simp only [hf, hg, RCLike.inner_apply, conj_trivial]
    ring
  rw [hi]
  simpa only [norm_normL2] using real_inner_le_norm (normL2 f) (normL2 g)

theorem norm_oneL2 [IsProbabilityMeasure μ] : ‖FiniteMean.oneL2 μ‖ = 1 := by
  have h : ‖FiniteMean.oneL2 μ‖ ^ 2 = 1 := by
    rw [BoundedWeight.l2_norm_sq_integral]
    calc
      _ = ∫ _, (1 : ℝ) ∂μ := integral_congr_ae ((FiniteMean.oneL2_ae μ).mono
        (fun x hx => by simp only [hx, norm_one, one_pow]))
      _ = 1 := by simp
  nlinarith [norm_nonneg (FiniteMean.oneL2 μ)]

theorem integral_norm_le [IsProbabilityMeasure μ] (f : Lp E 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  have hi : (∫ x, ‖f x‖ ∂μ) = inner ℝ (normL2 f) (FiniteMean.oneL2 μ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [normL2_ae f, FiniteMean.oneL2_ae μ] with x hf h1
    simp only [hf, h1, RCLike.inner_apply, conj_trivial, one_mul]
  rw [hi]
  simpa only [norm_normL2, norm_oneL2, mul_one] using
    real_inner_le_norm (normL2 f) (FiniteMean.oneL2 μ)

theorem mean_tendsto [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    {f : ι → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun i => ∫ x, f i x ∂μ) l (𝓝 (∫ x, u x ∂μ)) := by
  have h := ((FiniteMean.average μ).continuous.tendsto u).comp hf
  change Tendsto (fun i => FiniteMean.average μ (f i)) l (𝓝 (FiniteMean.average μ u)) at h
  simpa [FiniteMean.average_apply, FiniteMean.mean] using h

theorem pairing_tendsto {ι : Type*} {l : Filter ι}
    {f g : ι → Lp ℝ 2 μ} {u v : Lp ℝ 2 μ}
    (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun i => ∫ x, f i x * g i x ∂μ) l (𝓝 (∫ x, u x * v x ∂μ)) := by
  have h := Tendsto.inner (𝕜 := ℝ) hg hf
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial] using h

end HotSpots.L2Estimates
