import HotSpots.Foundations.EqualWeightMeasures
import HotSpots.Foundations.WeightedStepGeometry

/-! Equal measures preserve the actual scalar pairing and graph energy. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.BoundedWeight
variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W V : BoundedWeight μ)

theorem changeL2_inner_of_measure_eq (he : W.measure = V.measure) (f g : Lp E 2 W.measure) :
    inner ℝ (W.changeL2 V f) (W.changeL2 V g) = inner ℝ f g := by
  rw [changeL2_inner, ← he, L2.inner_def]

end HotSpots.BoundedWeight
namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W V : Weight D)

theorem changeWeight_energy_of_measure_eq (he : W.measure = V.measure) (u v : graph W) :
    energy V (changeWeight W V u) (changeWeight W V v) = energy W u v := by
  rw [energy, changeWeight_gradient, changeWeight_gradient]
  exact W.changeL2_inner_of_measure_eq V he _ _

end HotSpots.WeightedSobolev
