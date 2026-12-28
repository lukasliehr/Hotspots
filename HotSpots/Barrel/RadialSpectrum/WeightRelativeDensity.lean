import HotSpots.Core.Interval.WeightedGraphChange
import HotSpots.Sobolev.WeakGradient.DensityPerturbation

/-! The ratio of two actual bounded positive weights is their exact
relative density, including the representatives of the changed weak graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.BoundedWeight
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (W V : BoundedWeight μ)

def relativeDensity (x : α) : ℝ≥0 := V.density x / W.density x

theorem relativeDensity_measurable : AEMeasurable (W.relativeDensity V) W.measure :=
  (V.measurable.div W.measurable).mono_ac W.absolutelyContinuous

theorem relativeDensity_measure : DensityPerturbation.measure (μ := W.measure) (W.relativeDensity V) =
    V.measure := by
  change W.measure.withDensity (fun x => ((V.density x / W.density x : ℝ≥0) : ℝ≥0∞)) = V.measure
  refine (withDensity_mul₀ W.measurable.coe_nnreal_ennreal
    (V.measurable.div W.measurable).coe_nnreal_ennreal).symm.trans ?_
  apply withDensity_congr_ae
  filter_upwards [W.lower_bound] with x hx
  have hp : W.density x ≠ 0 := (W.lower_pos.trans_le hx).ne'
  change (W.density x : ℝ≥0∞) * ((V.density x / W.density x : ℝ≥0) : ℝ≥0∞) = _
  rw [← ENNReal.coe_mul]
  congr 1
  exact mul_div_cancel₀ _ hp

end HotSpots.BoundedWeight

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W V : Weight D)

theorem changeWeight_scalar_ae (u : graph W) :
    scalarMap V (changeWeight W V u) =ᵐ[V.measure] scalarMap W u := by
  exact (V.fromBase_ae ℝ _).trans
    (V.absolutelyContinuous.ae_eq (W.toBase_ae ℝ (scalarMap W u)))

theorem changeWeight_gradient_ae (u : graph W) :
    gradientMap V (changeWeight W V u) =ᵐ[V.measure] gradientMap W u := by
  exact (V.fromBase_ae (Space d) _).trans
    (V.absolutelyContinuous.ae_eq (W.toBase_ae (Space d) (gradientMap W u)))

end HotSpots.WeightedSobolev
