import HotSpots.Sobolev.WeakGradient.WeightNormalization

/-! Almost-everywhere equality of density representatives gives equality of the actual measures. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped NNReal ENNReal

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (w v : BoundedWeight μ)

theorem measure_eq_of_real_density
    (he : (fun x => (w.density x : ℝ)) =ᵐ[μ] (fun x => (v.density x : ℝ))) : w.measure = v.measure := by
  apply withDensity_congr_ae
  filter_upwards [he] with x hx
  have hnn : w.density x = v.density x := NNReal.coe_injective hx
  exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hnn

theorem normalize_measure_eq [IsFiniteMeasure μ] (hμ : μ ≠ 0) (he : w.measure = v.measure) :
    (w.normalize hμ).measure = (v.normalize hμ).measure := by
  rw [w.measure_normalize hμ, v.measure_normalize hμ, he]

end HotSpots.BoundedWeight
