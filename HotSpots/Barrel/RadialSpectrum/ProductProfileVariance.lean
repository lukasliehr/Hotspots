import HotSpots.Barrel.Angular.ProductL2Projection
import HotSpots.Core.SpectralGap.ProductVariance

/-! The squared distance from a fiber average is the integral of the
actual fiber variances, for genuine product L2 classes. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ProductAverage

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν]

theorem remainder_norm_sq_variance (F : Lp ℝ 2 (μ.prod ν)) :
    ‖F - projection μ ν F‖ ^ 2 = ∫ x, ProbabilityVariance.variance ν (fun y => F (x, y)) ∂μ := by
  have h := projection_norm_square_split μ ν F
  rw [projection_apply, liftMap_norm] at h
  have he : ‖F - projection μ ν F‖ ^ 2 = ‖F‖ ^ 2 - ‖averageMap μ ν F‖ ^ 2 := by
    rw [projection_apply]
    linarith
  rw [he, BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
  have hA : (∫ x, ‖averageMap μ ν F x‖ ^ 2 ∂μ) = ∫ x, (average ν F x) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [averageMap_ae μ ν F] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [hA]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [integral_prod _ (Lp.memLp F).integrable_sq,
    ← integral_sub (Lp.memLp F).integrable_sq.integral_prod_left (average_memLp μ ν (Lp.memLp F)).integrable_sq]
  rfl

theorem fiber_variance_integrable (F : Lp ℝ 2 (μ.prod ν)) :
    Integrable (fun x => ProbabilityVariance.variance ν (fun y => F (x, y))) μ :=
  ProbabilityVariance.fiber_variance_integrable (Lp.memLp F).integrable_sq
    (average_memLp μ ν (Lp.memLp F)).integrable_sq

theorem remainder_norm_sq_centered (F : Lp ℝ 2 (μ.prod ν)) :
    ‖F - projection μ ν F‖ ^ 2 = ∫ q, (F q - average ν F q.1) ^ 2 ∂μ.prod ν := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F (projection μ ν F), projection_ae μ ν F] with q hq hp
  rw [hq, Pi.sub_apply, hp, Real.norm_eq_abs, sq_abs]

end HotSpots.ProductAverage
