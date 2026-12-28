import HotSpots.Core.Interval.IntervalHeatSupNorm
import HotSpots.Core.Interval.IntervalSurvivalTime

/-! Uniform ground-rate survival bounds for the actual interval operators. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.IntervalPerturbation
open HotSpots.Interval WeightedSobolev

theorem uniform_survival_bound {A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Icc 0 ε₀, ∀ t : ℝ≥0, ∀ ht : 1 ≤ t,
        ‖Real.exp (mixedValue hA a ε 0 * (t : ℝ)) •
          mixedHeatContinuous hA (probabilityWeight hA a ε) t (heatTimePos t ht)
            (FiniteMean.oneL2 (probabilityWeight hA a ε).measure)‖ ≤ C := by
  obtain ⟨ε₀, C, γ, hε₀, hC, hγ, hb⟩ := uniform_heat_bounds hA ha
  refine ⟨ε₀, C, hε₀, hC, ?_⟩
  intro ε hε t ht
  apply (ContinuousMap.norm_le _ hC.le).mpr
  intro x
  have hf : ∀ᵐ y ∂(probabilityWeight hA a ε).measure,
      ‖FiniteMean.oneL2 (probabilityWeight hA a ε).measure y‖ ≤ 1 := by
    filter_upwards [FiniteMean.oneL2_ae (probabilityWeight hA a ε).measure] with y hy
    rw [hy, norm_one]
  have hh := (hb ε hε t ht _ 1 zero_le_one hf x x.property).2
  change ‖Real.exp (mixedValue hA a ε 0 * (t : ℝ)) *
    mixedHeatValue hA (probabilityWeight hA a ε) t (heatTimePos t ht)
      (FiniteMean.oneL2 (probabilityWeight hA a ε).measure) x‖ ≤ C
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq
  rw [mul_one, ← mul_assoc, mul_comm (Real.exp _) C, mul_assoc, ← Real.exp_add]
  simp only [neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

end HotSpots.IntervalPerturbation
