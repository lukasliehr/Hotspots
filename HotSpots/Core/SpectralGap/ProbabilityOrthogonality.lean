import HotSpots.Core.SpectralGap.L2Covariance

/-! A normalized density square root and its orthogonal transformed input
give the exact lower bound on the original probability variance. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteMean

theorem orthogonal_one_variance_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (one η g : E) (h₁ : ‖one‖ ^ 2 = 1) (hη : ‖η‖ ^ 2 = 1) (hg : inner ℝ g η = 0) :
    (inner ℝ one η) ^ 2 * ‖g‖ ^ 2 ≤ ‖g‖ ^ 2 - (inner ℝ g one) ^ 2 := by
  have hp : ‖one - (inner ℝ one η) • η‖ ^ 2 = 1 - (inner ℝ one η) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, h₁, hη]
    ring
  have hs := real_inner_mul_inner_self_le g (one - (inner ℝ one η) • η)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp] at hs
  simp only [inner_sub_right, real_inner_smul_right, hg, mul_zero, sub_zero] at hs
  nlinarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem inner_toLp_eq_integral_mul {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx, hy, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_toLp_sq_real {f : α → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

theorem probability_orthogonal_variance_lower [IsProbabilityMeasure μ] {η g : α → ℝ}
    (hη : MemLp η 2 μ) (hg : MemLp g 2 μ) (hη₁ : (∫ x, η x ^ 2 ∂μ) = 1)
    (horth : (∫ x, g x * η x ∂μ) = 0) :
    (∫ x, η x ∂μ) ^ 2 * (∫ x, g x ^ 2 ∂μ) ≤ (∫ x, g x ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2 := by
  have h₁ : ‖(memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ => (1 : ℝ))‖ ^ 2 = 1 := by
    rw [norm_toLp_sq_real]
    simp
  have h := orthogonal_one_variance_lower
    ((memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ => (1 : ℝ))) (hη.toLp η) (hg.toLp g)
    h₁ (by rw [norm_toLp_sq_real, hη₁]) (by rw [inner_toLp_eq_integral_mul, horth])
  simpa only [inner_toLp_eq_integral_mul, norm_toLp_sq_real, one_mul, mul_one] using h

end HotSpots.FiniteMean
