import HotSpots.Heat.Gradient.NeumannHeatGradient
import HotSpots.Heat.Semigroup.NeumannHeatOrder

/-! The actual Neumann heat lift fixes the constant graph vector. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal
namespace HotSpots.WeightedSobolev
theorem neumannHeatLift_one {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    [IsFiniteMeasure (volume.restrict D)] (t : ℝ≥0) (ht : 0 < t) :
    neumannHeatLift W hd ho hb hc hn t ht (FiniteMean.oneL2 W.measure) = constantOne W := by
  apply scalarMap_injective W ho
  rw [neumannHeatLift_scalar, neumannHeat_one, constantOne_scalar]
end HotSpots.WeightedSobolev
