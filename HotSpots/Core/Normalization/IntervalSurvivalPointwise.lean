import HotSpots.Core.Interval.IntervalSurvivalUniform
import HotSpots.Core.Normalization.IntervalProbabilitySurvival

/-! The uniform interval survival estimate evaluated at every point of the closed interval. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.IntervalPerturbation

theorem uniform_survival_pointwise {A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε ∈ Icc 0 ε₀, ∀ t : ℝ, ∀ ht : 1 ≤ t, ∀ x ∈ Icc 0 A,
        Real.exp (mixedValue hA a ε 0 * t) *
          Interval.survivalValue hA (probabilityWeight hA a ε) t.toNNReal
            (Real.toNNReal_pos.mpr (lt_of_lt_of_le zero_lt_one ht)) x ≤ C := by
  obtain ⟨ε₀, C, hε₀, hC, hb⟩ := uniform_survival_bound hA ha
  refine ⟨ε₀, C, hε₀, hC, ?_⟩
  intro ε hε t ht x hx
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have htt : 1 ≤ t.toNNReal := by exact_mod_cast (show (1 : ℝ) ≤ (t.toNNReal : ℝ) by simpa [Real.toNNReal_of_nonneg ht0])
  have hh := (ContinuousMap.norm_le _ hC.le).mp (hb ε hε t.toNNReal htt) ⟨x, hx⟩
  change ‖Real.exp (mixedValue hA a ε 0 * (t.toNNReal : ℝ)) *
    Interval.survivalValue hA (probabilityWeight hA a ε) t.toNNReal _ x‖ ≤ C at hh
  rw [Real.coe_toNNReal t ht0, Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

end HotSpots.IntervalPerturbation
