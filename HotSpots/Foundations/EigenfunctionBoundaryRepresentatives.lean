import HotSpots.Foundations.Basic

/-! Continuous closure representatives realize the extrema in the original
`HotSpots.HS` definition and give canonical witnesses in the ratio set. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.StatementAudit

/-- On a bounded convex domain of positive dimension, both signed maxima in
`HotSpots.HS` are attained and are the least upper bounds in `maxOn`. -/
theorem representative_extrema {d : ℕ} {K : Set (Space (d + 1))}
    {u : Space (d + 1) → ℝ} (hK : IsBoundedConvexDomain K)
    (hu : ContinuousOn u (closure K)) :
    (∃ x ∈ closure K, u x = maxOn (closure K) u) ∧
      IsLUB (u '' closure K) (maxOn (closure K) u) ∧
      (∃ x ∈ frontier K, u x = maxOn (frontier K) u) ∧
      IsLUB (u '' frontier K) (maxOn (frontier K) u) := by
  refine ⟨closure_max_attained hK hu,
    maxOn_isLUB (closure_compact hK) (hK.1.mono subset_closure) hu,
    frontier_max_attained hK hu, ?_⟩
  exact maxOn_isLUB (frontier_compact hK) (frontier_nonempty hK)
    (hu.mono frontier_subset_closure)

/-- A continuous representative of an actual first eigenfunction contributes
its original signed hot-spots ratio to the dimension's ratio set. -/
theorem first_eigenfunction_ratio_mem {d : ℕ} {K : Set (Space d)} {μ : ℝ}
    {u : Space d → ℝ} (hK : IsBoundedConvexDomain K)
    (hu : IsFirstNeumannEigenfunction K μ u)
    (hcont : ContinuousOn u (closure K)) :
    HS K u ∈ convexHotSpotsRatios d := by
  exact ⟨K, μ, u, hK, hu, hcont, rfl⟩

/-- The original ratio is independent of the chosen continuous closure
representative of the same almost-everywhere eigenfunction. -/
theorem first_eigenfunction_ratio_congr {d : ℕ} {K : Set (Space d)} {μ : ℝ}
    {u v : Space d → ℝ} (hK : IsBoundedConvexDomain K)
    (hu : IsFirstNeumannEigenfunction K μ u)
    (hucont : ContinuousOn u (closure K)) (hvcont : ContinuousOn v (closure K))
    (hae : u =ᵐ[volume.restrict K] v) :
    HS K u = HS K v ∧ HS K v ∈ convexHotSpotsRatios d := by
  have heq := HS_independent_of_representative hK.2.1 hucont hvcont hae
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact first_eigenfunction_ratio_mem hK hu hucont

end HotSpots.StatementAudit
