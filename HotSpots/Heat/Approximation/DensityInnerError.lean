import HotSpots.Sobolev.WeakGradient.DensityPerturbation

/-! Vector-valued L2 pairing errors under a relative density perturbation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.DensityPerturbation

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_error (r : α → ℝ≥0) (hr : AEMeasurable r μ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hclose : ∀ᵐ x ∂μ, |(r x : ℝ) - 1| ≤ δ)
    (f g : Lp E 2 μ) :
    |(∫ x, inner ℝ (f x) (g x) ∂measure (μ := μ) r) - inner ℝ f g| ≤
      δ * ‖f‖ * ‖g‖ := by
  rw [L2.inner_def]
  calc
    _ ≤ δ * ∫ x, ‖inner ℝ (f x) (g x)‖ ∂μ :=
      integral_error r hr hδ hclose (L2.integrable_inner f g)
    _ ≤ δ * ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
      apply mul_le_mul_of_nonneg_left _ hδ
      apply integral_mono (L2.integrable_inner f g).norm
        ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm)
      intro x
      exact norm_inner_le_norm _ _
    _ ≤ δ * (‖f‖ * ‖g‖) :=
      mul_le_mul_of_nonneg_left (L2Estimates.integral_norm_mul_le f g) hδ
    _ = _ := by ring

end HotSpots.DensityPerturbation
