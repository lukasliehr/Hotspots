import HotSpots.Sobolev.Compactness.FiniteMean

/-! Cauchy--Schwarz for actual scalar L2 representatives and their
probability-centered covariance. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteMean

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integral_mul_sq_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have he : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp only [hx, hy, RCLike.inner_apply, conj_trivial]
    ring
  have hn {h : α → ℝ} (hh : MemLp h 2 μ) : ‖hh.toLp h‖ ^ 2 = ∫ x, h x ^ 2 ∂μ := by
    rw [BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hs := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  simpa only [he, real_inner_self_eq_norm_sq, hn, ← pow_two] using hs

theorem probability_variance_eq [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
  rw [integral_sub_const_sq μ hf]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  ring

theorem probability_covariance_centered [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) =
      ∫ x, (f x - ∫ y, f y ∂μ) * (g x - ∫ y, g y ∂μ) ∂μ := by
  have hfi := hf.integrable (by norm_num)
  have hgi := hg.integrable (by norm_num)
  have he : (fun x => (f x - ∫ y, f y ∂μ) * (g x - ∫ y, g y ∂μ)) =
      (fun x => f x * g x - (∫ y, g y ∂μ) * f x - (∫ y, f y ∂μ) * g x +
        (∫ y, f y ∂μ) * (∫ y, g y ∂μ)) := by
    funext x
    ring
  rw [he, integral_add
    (f := fun x => f x * g x - (∫ y, g y ∂μ) * f x - (∫ y, f y ∂μ) * g x)
    (g := fun _ => (∫ y, f y ∂μ) * (∫ y, g y ∂μ))
    (((hf.integrable_mul hg).sub (hfi.const_mul _)).sub (hgi.const_mul _)) (integrable_const _),
    integral_sub (f := fun x => f x * g x - (∫ y, g y ∂μ) * f x)
      (g := fun x => (∫ y, f y ∂μ) * g x)
      ((hf.integrable_mul hg).sub (hfi.const_mul _)) (hgi.const_mul _),
    integral_sub (f := fun x => f x * g x) (g := fun x => (∫ y, g y ∂μ) * f x)
      (hf.integrable_mul hg) (hfi.const_mul _),
    integral_const_mul, integral_const_mul, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

end HotSpots.FiniteMean
