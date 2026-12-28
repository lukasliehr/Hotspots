import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Relative density bounds compare the actual weighted squared L2 norms.
Both weights use the same base representative; normalization is not needed. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_fromBase_compare_upper (w v : BoundedWeight μ) (M : ℝ)
    (h : ∀ᵐ x ∂μ, (v.density x : ℝ) ≤ M * (w.density x : ℝ)) (f : Lp F 2 μ) :
    ‖v.fromBase F f‖ ^ 2 ≤ M * ‖w.fromBase F f‖ ^ 2 := by
  rw [v.norm_fromBase_sq, w.norm_fromBase_sq, ← integral_const_mul]
  apply integral_mono_ae (v.density_norm_sq_integrable f) ((w.density_norm_sq_integrable f).const_mul M)
  filter_upwards [h] with x hx
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hx (sq_nonneg ‖f x‖)

theorem norm_fromBase_compare_lower (w v : BoundedWeight μ) (m : ℝ)
    (h : ∀ᵐ x ∂μ, m * (w.density x : ℝ) ≤ (v.density x : ℝ)) (f : Lp F 2 μ) :
    m * ‖w.fromBase F f‖ ^ 2 ≤ ‖v.fromBase F f‖ ^ 2 := by
  rw [v.norm_fromBase_sq, w.norm_fromBase_sq, ← integral_const_mul]
  apply integral_mono_ae ((w.density_norm_sq_integrable f).const_mul m) (v.density_norm_sq_integrable f)
  filter_upwards [h] with x hx
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hx (sq_nonneg ‖f x‖)

end HotSpots.BoundedWeight
