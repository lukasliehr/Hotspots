import HotSpots.Core.Normalization.CoreProductDensity
import HotSpots.Core.SpectralGap.CoreMixedPlateauMass

/-! The exceptional cylinder mass is exactly its Gaussian transverse mass. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
namespace HotSpots.CoreProduct
open WeightedSobolev ProductCylinderWeight IntervalPerturbation

theorem transverse_mass {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    {E : Set (Space n)} (hE : MeasurableSet E) :
    (weight hA ε hn hR).measure.real {z | (Cylinder.coordinate n z).2 ∈ E} =
      (GaussianBall.probability n hn hR).real E := by
  have hm := (measurePreserving_snd (μ := (probabilityWeight hA 2 ε).measure)
    (ν := (GaussianBall.weight n hn hR).measure)).comp
    (coordinate_weighted (probabilityWeight hA 2 ε) (GaussianBall.weight n hn hR))
  have hh := congrArg (fun μ : Measure (Space n) => μ E) hm.map_eq
  rw [Measure.map_apply hm.measurable hE] at hh
  exact congrArg ENNReal.toReal hh

theorem exceptional_mass {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    {a : Space n → ℝ} (ha : Continuous a) :
    (weight hA ε hn hR).measure.real {z | a (Cylinder.coordinate n z).2 ≠ 2} =
      CoreMixed.exceptionalProbability n hn hR a := by
  have hE : MeasurableSet {y : Space n | a y ≠ 2} :=
    (isClosed_singleton.preimage ha).isOpen_compl.measurableSet
  exact transverse_mass hA ε hn hR (E := {y | a y ≠ 2}) hE

end HotSpots.CoreProduct
