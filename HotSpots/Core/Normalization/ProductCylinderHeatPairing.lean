import HotSpots.Core.Normalization.ProductCylinderSeparatedHeat
import HotSpots.Core.Interval.IntervalSurvivalTime
import HotSpots.Heat.Semigroup.NeumannHeatMass
import HotSpots.Heat.Semigroup.TruncationTests

/-! Axial survival is at most one in nonnegative pairings of separated product heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.ProductCylinderWeight
open WeightedSobolev

theorem interval_survival_inner_bounds {A : ℝ} (hA : 0 < A) (W : Weight (Interval.domain A))
    [IsProbabilityMeasure W.measure] (t : ℝ≥0) :
    inner ℝ (FiniteMean.oneL2 W.measure)
      (Interval.mixedHeat hA W t (FiniteMean.oneL2 W.measure)) ∈ Icc 0 1 := by
  rw [real_inner_comm, FiniteMean.inner_one_eq_integral]
  have hh := Interval.survival_bounds hA W t
  constructor
  · exact integral_nonneg_of_ae (hh.mono fun _ h => h.1)
  · have hi := (Lp.memLp (Interval.mixedHeat hA W t (FiniteMean.oneL2 W.measure))).integrable (by norm_num)
    exact (integral_mono_ae hi (integrable_const (1 : ℝ)) (hh.mono fun _ h => h.2)).trans_eq (by simp)

theorem transverse_heat_pairing_le {n : ℕ} {A a ε : ℝ} {B : Set (Space n)}
    (WB : Weight B) [IsProbabilityMeasure WB.measure]
    (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B)
    (hn : B.Nonempty) (hnDim : 0 < n) (hd : SmoothGraphDensity WB)
    (ρ g : ScalarL2 WB) (hρ : ∀ᵐ y ∂WB.measure, 0 ≤ ρ y) (hg : ∀ᵐ y ∂WB.measure, 0 ≤ g y)
    (t : ℝ≥0) :
    inner ℝ
      (separated (intervalWeight hA a ε) WB (FiniteMean.oneL2 (intervalWeight hA a ε).measure) ρ)
      (Cylinder.mixedHeat hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB) t
        (separated (intervalWeight hA a ε) WB (FiniteMean.oneL2 (intervalWeight hA a ε).measure) g)) ≤
      inner ℝ ρ (neumannHeat WB hnDim ho hb hc hn t g) := by
  rw [mixedHeat_separated WB hA ho hb hc hn hnDim hd, separated_inner]
  have hS := (interval_survival_inner_bounds hA (intervalWeight hA a ε) t).2
  have hpos := OrderL2.inner_nonneg ρ (neumannHeat WB hnDim ho hb hc hn t g) hρ
    (neumannHeat_nonnegative WB hnDim ho hb hc hn t g hg)
  exact (mul_le_mul_of_nonneg_right hS hpos).trans_eq (one_mul _)

end HotSpots.ProductCylinderWeight
