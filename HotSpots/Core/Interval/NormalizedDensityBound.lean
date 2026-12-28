import HotSpots.Sobolev.WeakGradient.WeightNormalization

/-! Quantitative lower bounds for an actual probability-normalized density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem mass_real_pos (w : BoundedWeight μ) (hμ : μ ≠ 0) : 0 < w.measure.real univ :=
  ENNReal.toReal_pos (w.mass_ne_zero hμ) w.mass_lt_top.ne

theorem normalize_density (w : BoundedWeight μ) (hμ : μ ≠ 0) (x : α) :
    ((w.normalize hμ).density x : ℝ) = (w.measure.real univ)⁻¹ * (w.density x : ℝ) := by
  unfold normalize scale
  rw [NNReal.coe_mul, NNReal.coe_inv]
  rfl

theorem normalize_density_lower (w : BoundedWeight μ) (hμ : μ ≠ 0)
    {m A : ℝ} (hm : 0 ≤ m) (_hA : 0 < A)
    (hd : ∀ᵐ x ∂μ, m ≤ (w.density x : ℝ)) (hZ : w.measure.real univ ≤ A) :
    ∀ᵐ x ∂μ, m / A ≤ ((w.normalize hμ).density x : ℝ) := by
  filter_upwards [hd] with x hx
  rw [w.normalize_density hμ x]
  calc
    m / A ≤ m / w.measure.real univ := div_le_div_of_nonneg_left hm (w.mass_real_pos hμ) hZ
    _ ≤ (w.density x : ℝ) / w.measure.real univ :=
      div_le_div_of_nonneg_right hx (w.mass_real_pos hμ).le
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

end HotSpots.BoundedWeight
