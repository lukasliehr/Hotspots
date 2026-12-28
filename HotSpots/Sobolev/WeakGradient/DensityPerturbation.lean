import HotSpots.Sobolev.WeakGradient.L2IntegralEstimates

/-! Quantitative perturbation estimates for a merely measurable nonnegative density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.DensityPerturbation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  (r : α → ℝ≥0) (hr : AEMeasurable r μ) {δ : ℝ}
  (hδ : 0 ≤ δ) (hclose : ∀ᵐ x ∂μ, |(r x : ℝ) - 1| ≤ δ)

def measure : Measure α := μ.withDensity (fun x => (r x : ℝ≥0∞))

include hclose in
theorem bounds : ∀ᵐ x ∂μ, 1 - δ ≤ (r x : ℝ) ∧ (r x : ℝ) ≤ 1 + δ := by
  filter_upwards [hclose] with x hx
  rcases abs_le.mp hx with ⟨hl, hu⟩
  constructor <;> linarith

include hr in
theorem integral_density (f : α → ℝ) :
    (∫ x, f x ∂measure (μ := μ) r) = ∫ x, (r x : ℝ) * f x ∂μ :=
  integral_withDensity_eq_integral_smul₀ hr f

include hr hδ hclose in
theorem density_mul_integrable {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => (r x : ℝ) * f x) μ := by
  apply (hf.norm.const_mul (1 + δ)).mono
    ((hr.coe_nnreal_real.aestronglyMeasurable).mul hf.aestronglyMeasurable)
  filter_upwards [bounds r hclose] with x hx
  change ‖(r x : ℝ) * f x‖ ≤ ‖(1 + δ) * ‖f x‖‖
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (r x).coe_nonneg,
    Real.norm_of_nonneg (add_nonneg zero_le_one hδ), norm_norm]
  exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)

include hr hδ hclose in
theorem integrable_changed {f : α → ℝ} (hf : Integrable f μ) :
    Integrable f (measure (μ := μ) r) :=
  (integrable_withDensity_iff_integrable_coe_smul₀ hr).mpr
    (density_mul_integrable r hr hδ hclose hf)

include hr hδ hclose in
theorem integral_error {f : α → ℝ} (hf : Integrable f μ) :
    |(∫ x, f x ∂measure (μ := μ) r) - ∫ x, f x ∂μ| ≤ δ * ∫ x, ‖f x‖ ∂μ := by
  rw [integral_density r hr, ← integral_sub (density_mul_integrable r hr hδ hclose hf) hf]
  calc
    _ ≤ ∫ x, δ * ‖f x‖ ∂μ := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hf.norm.const_mul δ)
      filter_upwards [hclose] with x hx
      have he : (r x : ℝ) * f x - f x = ((r x : ℝ) - 1) * f x := by ring
      rw [he, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = _ := integral_const_mul _ _

include hr hδ hclose in
theorem mean_error [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ) :
    |(∫ x, f x ∂measure (μ := μ) r) - ∫ x, f x ∂μ| ≤ δ * ‖f‖ :=
  (integral_error r hr hδ hclose ((Lp.memLp f).integrable (by norm_num))).trans
    (mul_le_mul_of_nonneg_left (L2Estimates.integral_norm_le f) hδ)

include hr hδ hclose in
theorem pairing_error (f g : Lp ℝ 2 μ) :
    |(∫ x, f x * g x ∂measure (μ := μ) r) - ∫ x, f x * g x ∂μ| ≤ δ * ‖f‖ * ‖g‖ := by
  have hi : Integrable (fun x => f x * g x) μ := (Lp.memLp f).integrable_mul (Lp.memLp g)
  calc
    _ ≤ δ * ∫ x, ‖f x * g x‖ ∂μ := integral_error r hr hδ hclose hi
    _ = δ * ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp only [norm_mul]
    _ ≤ δ * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left (L2Estimates.integral_norm_mul_le f g) hδ
    _ = _ := by ring

include hr hδ hclose in
theorem nonnegative_comparison {f : α → ℝ} (hf : Integrable f μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (1 - δ) * (∫ x, f x ∂μ) ≤ (∫ x, f x ∂measure (μ := μ) r) ∧
    (∫ x, f x ∂measure (μ := μ) r) ≤ (1 + δ) * (∫ x, f x ∂μ) := by
  rw [integral_density r hr, ← integral_const_mul, ← integral_const_mul]
  constructor
  · apply integral_mono_ae (hf.const_mul _) (density_mul_integrable r hr hδ hclose hf)
    filter_upwards [bounds r hclose, hpos] with x hx hp
    exact mul_le_mul_of_nonneg_right hx.1 hp
  · apply integral_mono_ae (density_mul_integrable r hr hδ hclose hf) (hf.const_mul _)
    filter_upwards [bounds r hclose, hpos] with x hx hp
    exact mul_le_mul_of_nonneg_right hx.2 hp

include hr hδ hclose in
theorem l2_square_comparison {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 μ) :
    (1 - δ) * ‖f‖ ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂measure (μ := μ) r) ∧
    (∫ x, ‖f x‖ ^ 2 ∂measure (μ := μ) r) ≤ (1 + δ) * ‖f‖ ^ 2 := by
  rw [BoundedWeight.l2_norm_sq_integral]
  exact nonnegative_comparison r hr hδ hclose (Lp.memLp f).norm.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)

end HotSpots.DensityPerturbation
