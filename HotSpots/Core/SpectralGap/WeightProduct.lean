import HotSpots.Core.SpectralGap.WeightRealIntegral
import HotSpots.Sobolev.WeakGradient.WeightNormalization

/-! Multiplying actual bounded positive densities constructs the changed
measure and its exact integral identity. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (W V : BoundedWeight μ)

def mul : BoundedWeight μ where
  density x := W.density x * V.density x
  measurable := W.measurable.mul V.measurable
  lower := W.lower * V.lower
  upper := W.upper * V.upper
  lower_pos := mul_pos W.lower_pos V.lower_pos
  lower_bound := by
    filter_upwards [W.lower_bound, V.lower_bound] with x hx hy
    exact mul_le_mul' hx hy
  upper_bound := by
    filter_upwards [W.upper_bound, V.upper_bound] with x hx hy
    exact mul_le_mul' hx hy

theorem measure_mul : (W.mul V).measure = W.measure.withDensity (fun x => (V.density x : ℝ≥0∞)) := by
  change μ.withDensity (fun x => ((W.density x * V.density x : ℝ≥0) : ℝ≥0∞)) = _
  simp only [ENNReal.coe_mul]
  exact withDensity_mul₀ W.measurable.coe_nnreal_ennreal V.measurable.coe_nnreal_ennreal

theorem integral_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : α → E) :
    (∫ x, F x ∂(W.mul V).measure) = ∫ x, (V.density x : ℝ) • F x ∂W.measure := by
  rw [measure_mul, integral_withDensity_eq_integral_smul₀ (V.measurable.mono_ac W.absolutelyContinuous)]
  rfl

theorem integral_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : α → ℝ} (hh : (fun x => (V.density x : ℝ)) =ᵐ[μ] h) (F : α → E) :
    (∫ x, F x ∂(W.mul V).measure) = ∫ x, h x • F x ∂W.measure := by
  rw [integral_mul]
  exact integral_congr_ae ((W.absolutelyContinuous.ae_eq hh).mono
    fun x hx => congrArg (fun t : ℝ => t • F x) hx)

theorem probability_mul [IsFiniteMeasure μ] (hV : (∫ x, (V.density x : ℝ) ∂W.measure) = 1) :
    IsProbabilityMeasure (W.mul V).measure := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := integral_mul W V (fun _ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at h
  exact h.trans hV

end HotSpots.BoundedWeight
