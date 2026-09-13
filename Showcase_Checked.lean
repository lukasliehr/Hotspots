import HotSpots

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace HotSpots

/-- Theorem 1.1 (Proposed conclusion).

For every η > 0, in every sufficiently large dimension there is a bounded
convex domain with a simple first nonzero Neumann eigenvalue and an
eigenfunction u such that `HS(K,u) > √e - η`.
Consequently (using the known upper bound cited in the paper),
`lim_{d → ∞} C_d^{cvx} = √e`.

`Real.exp 1` is e; `Tendsto ... atTop (𝓝 ...)` expresses this limit.
The continuous representative is explicit, as required for the paper's maxima.
-/
theorem main :
    (∀ η : ℝ, 0 < η →
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
        ∃ (K : Set (Space d)) (μ₁ : ℝ) (u : Space d → ℝ),
          IsBoundedConvexDomain K ∧
          IsSimpleFirstNeumannEigenfunction K μ₁ u ∧
          ContinuousOn u (closure K) ∧
          HS K u > Real.sqrt (Real.exp 1) - η) ∧
    Tendsto C_cvx atTop (𝓝 (Real.sqrt (Real.exp 1))) := by
  exact ⟨analytic_lower_conclusion, GaussianUpper.limit_of_lower_conclusion analytic_lower_conclusion⟩

end HotSpots

#print axioms HotSpots.main
