import HotSpots.Core.Interval.IntervalSurvivalDerivative
import HotSpots.Core.ProductMixing.ProductCylinderEigenbasis

/-! Endpoint and spatial derivative facts for the actual probability-weighted interval survival. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.IntervalPerturbation
open HotSpots.Interval WeightedSobolev RealLine ProductCylinderWeight

theorem probability_survival_derivative {A : ℝ} (hA : 0 < A) (a ε : ℝ)
    (t : ℝ≥0) (ht : 0 < t) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 A) ∧
      (∀ x ∈ Icc 0 A, HasDerivWithinAt (survivalValue hA (probabilityWeight hA a ε) t ht)
        (g x) (Icc 0 A) x ∧ 0 ≤ g x) ∧ g A = 0 := by
  let s := intervalScale hA a ε
  have hs : 0 < (s : ℝ) := intervalScale_pos hA a ε
  let w := fun x => (s : ℝ) * density a ε x
  have hw : ContinuousOn w (Icc 0 A) := continuousOn_const.mul (density_smooth a ε).continuous.continuousOn
  have hp : ∀ x ∈ Icc 0 A, 0 < w x := fun x _ => mul_pos hs (density_pos a ε x)
  apply survival_derivative_exists hA (probabilityWeight hA a ε) w _ hw hp t ht
  intro F
  rw [show probabilityWeight hA a ε =
      (continuousWeight hA (density a ε) (density_smooth a ε).continuous.continuousOn
        (fun x _ => density_pos a ε x)).scale s (intervalScale_pos hA a ε) from rfl,
    scaled_interval_integral, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp only [w]; ring

theorem probability_survival_zero {A : ℝ} (hA : 0 < A) (a ε : ℝ)
    (t : ℝ≥0) (ht : 0 < t) : survivalValue hA (probabilityWeight hA a ε) t ht 0 = 0 := by
  exact (mem_mixedSpace hA _ _).mp (mixedHeatLift hA (probabilityWeight hA a ε) t ht
    (FiniteMean.oneL2 (probabilityWeight hA a ε).measure)).property

theorem probability_survival_ae {A : ℝ} (hA : 0 < A) (a ε : ℝ)
    (t : ℝ≥0) (ht : 0 < t) :
    Interval.mixedHeat hA (probabilityWeight hA a ε) t
      (FiniteMean.oneL2 (probabilityWeight hA a ε).measure) =ᵐ[(probabilityWeight hA a ε).measure]
      (fun x => survivalValue hA (probabilityWeight hA a ε) t ht (RealLine.coordinate x)) := by
  apply (probabilityWeight hA a ε).ae_iff.mpr
  have hh := (RealLine.coordinate_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    (mixedHeatValue_ae hA (probabilityWeight hA a ε) t ht
      (FiniteMean.oneL2 (probabilityWeight hA a ε).measure)).symm
  filter_upwards [hh] with x hx
  simpa only [Function.comp_apply, RealLine.point_coordinate, survivalValue] using hx

end HotSpots.IntervalPerturbation
