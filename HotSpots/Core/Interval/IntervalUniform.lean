import HotSpots.Core.Interval.IntervalHeatSupNorm
import HotSpots.Core.Interval.IntervalGroundConvergence
import HotSpots.Core.Interval.IntervalNeumannGap

/-! Unconditional interval conclusions for the actual probability-weighted
variational realizations. The heat estimates are `uniform_heat_sup_norm`,
and the normalized ground projection is `probability_ground_projection`.
Both have all spectral and representative premises discharged. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.IntervalPerturbation

theorem probability_mixed_ground_tendsto : Tendsto
    (fun ε => HotSpots.Interval.mixedValue IntervalBaseline.length_pos
      (probabilityWeight IntervalBaseline.length_pos 2 ε) 0)
    (𝓝[≥] 0) (𝓝 IntervalBaseline.eigenvalue) := by
  simp only [probabilityWeight_mixedValue]
  exact mixed_ground_tendsto

theorem probability_neumann_gap {A a ε : ℝ} (hA : 0 < A) (ha : 2 ≤ a) (hε : 0 ≤ ε) :
    Real.exp (-ε * A ^ 2) * (1 + Real.pi ^ 2 / A ^ 2) ≤
      HotSpots.Interval.neumannValue hA (probabilityWeight hA a ε) 1 := by
  rw [probabilityWeight_neumannValue]
  exact neumann_gap_lower_bound hA ha hε

theorem baseline_ground_convergence_and_shape :
    Tendsto (fun ε => HotSpots.Interval.mixedValue IntervalBaseline.length_pos
      (probabilityWeight IntervalBaseline.length_pos 2 ε) 0)
      (𝓝[≥] 0) (𝓝 IntervalBaseline.eigenvalue) ∧
    TendstoUniformlyOn (fun ε => groundState IntervalBaseline.length_pos 2 ε)
      (fun t => (IntervalBaseline.phi t, deriv IntervalBaseline.phi t)) (𝓝[≥] 0) (Icc 0 4) ∧
    ∀ ε : ℝ, (ground IntervalBaseline.length_pos 2 ε).value 4 = 1 ∧
      (∀ t ∈ Ioc 0 4, 0 < (ground IntervalBaseline.length_pos 2 ε).value t) ∧
      (∀ t ∈ Ico 0 4, 0 < derivWithin (ground IntervalBaseline.length_pos 2 ε).value (Icc 0 4) t) := by
  refine ⟨probability_mixed_ground_tendsto, ground_c1_tendsto_baseline, ?_⟩
  intro ε
  exact ⟨(ground IntervalBaseline.length_pos 2 ε).normalized,
    (ground IntervalBaseline.length_pos 2 ε).positive,
    (ground IntervalBaseline.length_pos 2 ε).derivative_positive⟩

end HotSpots.IntervalPerturbation
