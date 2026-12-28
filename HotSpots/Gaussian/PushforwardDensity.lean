import HotSpots.Definitions

/-! Transporting a density through an actual measure-preserving map. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace HotSpots.MeasureTransport

theorem withDensity_map₀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    MeasurePreserving f (μ.withDensity (fun x => g (f x))) (ν.withDensity g) := by
  refine ⟨hf.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH hf.measurable]
  change (∫⁻ a, (H ∘ f) a ∂μ.withDensity (g ∘ f)) = ∫⁻ a, H a ∂ν.withDensity g
  rw [
    lintegral_withDensity_eq_lintegral_mul₀
      (hg.comp_quasiMeasurePreserving hf.quasiMeasurePreserving)
        ((hH.comp hf.measurable).aemeasurable),
    lintegral_withDensity_eq_lintegral_mul₀ hg hH.aemeasurable]
  have hi : AEMeasurable (g * H) (Measure.map f μ) := by
    rw [hf.map_eq]
    exact hg.mul hH.aemeasurable
  simpa only [Pi.mul_apply, Function.comp_apply, hf.map_eq] using
    (lintegral_map' hi hf.measurable.aemeasurable).symm

theorem withDensity_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ≥0∞} (hg : Measurable g) :
    MeasurePreserving f (μ.withDensity (fun x => g (f x))) (ν.withDensity g) :=
  withDensity_map₀ hf hg.aemeasurable

end HotSpots.MeasureTransport
