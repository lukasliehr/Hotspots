import HotSpots.Definitions

/-! Transporting a density through an actual measure-preserving map. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace HotSpots.MeasureTransport

theorem withDensity_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ≥0∞} (hg : Measurable g) :
    MeasurePreserving f (μ.withDensity (fun x => g (f x))) (ν.withDensity g) := by
  refine ⟨hf.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH hf.measurable]
  change (∫⁻ a, (H ∘ f) a ∂μ.withDensity (g ∘ f)) = ∫⁻ a, H a ∂ν.withDensity g
  rw [
    lintegral_withDensity_eq_lintegral_mul μ (hg.comp hf.measurable) (hH.comp hf.measurable),
    lintegral_withDensity_eq_lintegral_mul ν hg hH]
  exact hf.lintegral_comp (hg.mul hH)

end HotSpots.MeasureTransport
