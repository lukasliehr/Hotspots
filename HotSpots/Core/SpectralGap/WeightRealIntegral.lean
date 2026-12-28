import HotSpots.Core.SpectralGap.RealDensityWeight

/-! Integral and integrability transfer using a proved real representative
of the actual bounded density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (W : BoundedWeight μ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : α → ℝ} (hw : (fun x => (W.density x : ℝ)) =ᵐ[μ] w)

include hw in
theorem integral_real_density (F : α → E) : (∫ x, F x ∂W.measure) = ∫ x, w x • F x ∂μ := by
  rw [integral_density]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx]

include hw in
theorem integrable_real_density_iff (F : α → E) :
    Integrable F W.measure ↔ Integrable (fun x => w x • F x) μ := by
  have he : (fun x => (W.density x : ℝ) • F x) =ᵐ[μ] (fun x => w x • F x) :=
    hw.mono (fun x hx => congrArg (fun c : ℝ => c • F x) hx)
  constructor
  · intro hi
    exact ((integrable_withDensity_iff_integrable_coe_smul₀ W.measurable).mp hi).congr he
  · intro hi
    exact (integrable_withDensity_iff_integrable_coe_smul₀ W.measurable).mpr (hi.congr he.symm)

end HotSpots.BoundedWeight
