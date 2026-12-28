import HotSpots.Heat.Continuity.NeumannContinuousHeat
import HotSpots.Heat.Semigroup.NeumannHeatMass

/-! Exact mass preservation for the pointwise continuous Neumann heat. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]

theorem continuousNeumannHeat_integral (t : ℝ≥0) (f : C(closure D, ℝ)) :
    (∫ x, closureExtend (continuousNeumannHeat W hd ho hb hc hn hL hUc hw t f) x ∂W.measure) =
      ∫ x, closureExtend f x ∂W.measure := by
  calc
    _ = ∫ x, closureInput W ho hb
        (continuousNeumannHeat W hd ho hb hc hn hL hUc hw t f) x ∂W.measure :=
      integral_congr_ae (closureInput_ae W ho hb _).symm
    _ = ∫ x, neumannHeat W hd ho hb hc hn t (closureInput W ho hb f) x ∂W.measure := by
      rw [continuousNeumannHeat_input]
    _ = ∫ x, closureInput W ho hb f x ∂W.measure :=
      neumannHeat_integral W hd ho hb hc hn t _
    _ = _ := integral_congr_ae (closureInput_ae W ho hb f)

end HotSpots.WeightedSobolev
