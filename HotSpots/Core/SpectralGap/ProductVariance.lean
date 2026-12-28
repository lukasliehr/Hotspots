import HotSpots.Core.SpectralGap.ProbabilityVariance

/-! Total variance on an actual product measure, with explicit moment integrability. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ProbabilityVariance

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

theorem product_variance {F : α × β → ℝ} (hF : Integrable F (μ.prod ν))
    (hF₂ : Integrable (fun z => F z ^ 2) (μ.prod ν))
    (hM₂ : Integrable (fun x => (∫ y, F (x, y) ∂ν) ^ 2) μ) :
    variance (μ.prod ν) F = (∫ x, variance ν (fun y => F (x, y)) ∂μ) +
      variance μ (fun x => ∫ y, F (x, y) ∂ν) := by
  unfold variance
  rw [integral_sub hF₂.integral_prod_left hM₂, integral_prod _ hF₂, integral_prod _ hF]
  ring

omit [SFinite μ] in
theorem fiber_variance_integrable {F : α × β → ℝ}
    (hF₂ : Integrable (fun z => F z ^ 2) (μ.prod ν))
    (hM₂ : Integrable (fun x => (∫ y, F (x, y) ∂ν) ^ 2) μ) :
    Integrable (fun x => variance ν (fun y => F (x, y))) μ :=
  hF₂.integral_prod_left.sub hM₂

end HotSpots.ProbabilityVariance
