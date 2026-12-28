import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Integration against an actual density ratio, without regularity assumptions on the datum. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace HotSpots.BoundedWeight
theorem integral_mul_of_density_ratio {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (W V : BoundedWeight μ) {σ : α → ℝ}
    (hσ : ∀ᵐ x ∂μ, (V.density x : ℝ) = σ x * (W.density x : ℝ)) (f : α → ℝ) :
    (∫ x, σ x * f x ∂W.measure) = ∫ x, f x ∂V.measure := by
  rw [W.integral_density, V.integral_density]
  apply integral_congr_ae
  filter_upwards [hσ] with x hx
  simp only [smul_eq_mul, hx]
  ring
end HotSpots.BoundedWeight
