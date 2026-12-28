import HotSpots.Sobolev.Compactness.FiniteAveraging
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Orthogonal finite averaging and its L1-to-L2 estimate from positive cell mass. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteMean

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

theorem mass_mul_mean (f : α → ℝ) : μ.real univ * mean μ f = ∫ x, f x ∂μ := by
  by_cases hz : μ = 0
  · simp [hz, mean]
  have hm : μ.real univ ≠ 0 := (ENNReal.toReal_pos
    (fun h => hz (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top μ univ)).ne'
  unfold mean
  rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]

theorem mean_minimizes {f : α → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    (∫ x, (f x - mean μ f) ^ 2 ∂μ) ≤ ∫ x, (f x - c) ^ 2 ∂μ := by
  rw [integral_sub_const_sq μ hf, integral_sub_const_sq μ hf]
  have hm := mass_mul_mean μ f
  have hn := mul_nonneg (measureReal_nonneg (μ := μ) (s := univ)) (sq_nonneg (c - mean μ f))
  rw [← hm]
  nlinarith only [hn]

theorem mean_variance_decomposition {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (f x) ^ 2 ∂μ) =
      (∫ x, (f x - mean μ f) ^ 2 ∂μ) + μ.real univ * mean μ f ^ 2 := by
  rw [integral_sub_const_sq μ hf]
  have hm := mass_mul_mean μ f
  rw [← hm]
  ring

omit [IsFiniteMeasure μ] in
theorem mean_l1_bound {f : α → ℝ} {b : ℝ} (hb : 0 < b) (hm : b ≤ μ.real univ) :
    μ.real univ * mean μ f ^ 2 ≤ b⁻¹ * (∫ x, ‖f x‖ ∂μ) ^ 2 := by
  have hm0 : 0 < μ.real univ := hb.trans_le hm
  have hi : (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, ‖f x‖ ∂μ) ^ 2 := by
    have h := norm_integral_le_integral_norm (μ := μ) f
    have hn : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg (fun x => norm_nonneg (f x))
    have hs := (sq_le_sq₀ (norm_nonneg (∫ x, f x ∂μ)) hn).mpr h
    simpa only [Real.norm_eq_abs, sq_abs] using hs
  calc
    _ = (μ.real univ)⁻¹ * (∫ x, f x ∂μ) ^ 2 := by
      unfold mean
      field_simp
    _ ≤ (μ.real univ)⁻¹ * (∫ x, ‖f x‖ ∂μ) ^ 2 :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hm0.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ hb hm) (sq_nonneg _)

end HotSpots.FiniteMean

namespace HotSpots.FiniteAveraging

variable {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
variable [Fintype ι] (S : ι → Set α) (hS : ∀ i, MeasurableSet (S i))
variable (hdis : Pairwise fun i j => Disjoint (S i) (S j))
variable (hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ S i)

include hdis hcover

theorem norm_sq_decomposition (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ‖f - averaging μ S hS f‖ ^ 2 + ‖averaging μ S hS f‖ ^ 2 := by
  rw [norm_error_sq μ S hS hdis hcover, norm_averaging_sq μ S hS hdis hcover,
    ← Finset.sum_add_distrib, BoundedWeight.l2_norm_sq_integral,
    integral_partition μ S hS hdis hcover (Lp.memLp f).norm.integrable_sq]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Real.norm_eq_abs, sq_abs] using
    FiniteMean.mean_variance_decomposition (μ.restrict (S i)) ((Lp.memLp f).restrict (S i))

theorem norm_averaging_l1_bound {b : ℝ} (hb : 0 < b) (hm : ∀ i, b ≤ μ.real (S i))
    (f : Lp ℝ 2 μ) :
    ‖averaging μ S hS f‖ ^ 2 ≤ b⁻¹ * (∫ x, ‖f x‖ ∂μ) ^ 2 := by
  rw [norm_averaging_sq μ S hS hdis hcover]
  calc
    _ ≤ ∑ i, b⁻¹ * (∫ x in S i, ‖f x‖ ∂μ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact FiniteMean.mean_l1_bound (μ.restrict (S i)) hb (by simpa using hm i)
    _ = b⁻¹ * ∑ i, (∫ x in S i, ‖f x‖ ∂μ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ b⁻¹ * (∑ i, ∫ x in S i, ‖f x‖ ∂μ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => integral_nonneg (fun x => norm_nonneg (f x)))
    _ = _ := by
      rw [← integral_partition μ S hS hdis hcover ((Lp.memLp f).integrable (by norm_num)).norm]

end HotSpots.FiniteAveraging
