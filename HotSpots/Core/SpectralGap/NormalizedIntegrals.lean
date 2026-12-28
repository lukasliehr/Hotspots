import HotSpots.Sobolev.WeakGradient.WeightNormalization

/-! Exact integral scaling and unchanged integrability for the constructed
probability normalization of a bounded positive weight. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  (W : BoundedWeight μ) (hμ : μ ≠ 0)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_normalize (F : α → E) :
    (∫ x, F x ∂(W.normalize hμ).measure) = (W.measure.real univ)⁻¹ • ∫ x, F x ∂W.measure := by
  rw [measure_normalize, integral_smul_measure, ENNReal.toReal_inv]
  rfl

omit [NormedSpace ℝ E] in
theorem integrable_normalize_iff (F : α → E) :
    Integrable F (W.normalize hμ).measure ↔ Integrable F W.measure := by
  rw [← memLp_one_iff_integrable, ← memLp_one_iff_integrable,
    (W.normalize hμ).memLp_iff, W.memLp_iff]

end HotSpots.BoundedWeight
