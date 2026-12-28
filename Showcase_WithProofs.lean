import HotSpots

/-!
# Convex domains and the asymptotic hot spots ratio

The statements of `Showcase.lean` with their proofs, in the order of `Results/results.pdf`.
The definitions are those of `HotSpots/Definitions.lean`, which `Showcase.lean` reproduces.
The proofs use the following results of the library in `HotSpots`.

* Lemma 1.1 is `source_ratio_basics` in `HotSpots/Ratio/RatioBasics.lean`.
* Theorem 1.2 is `analytic_lower_conclusion` in `HotSpots/Assembly/AnalyticMainAssembly.lean`.
* Theorem 1.3 and Corollary 1.4 follow from `GaussianUpper.eventually_upper` and
  `GaussianUpper.limit_of_lower_conclusion` in `HotSpots/UpperBound/GaussianUpperLimit.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace HotSpots

/-- Lemma 1.1. Let d ≥ 1, let K ⊆ ℝᵈ be a bounded convex domain, and let u be an
eigenfunction for the first nonzero Neumann eigenvalue of K that is continuous on K̄.
Then u attains its maximum over K̄ and its maximum over ∂K, the maximum over ∂K is
positive, and HS(K,u) ≥ 1. -/
theorem ratio_well_defined {d : ℕ} (hd : 1 ≤ d) {K : Set (Space d)} {μ₁ : ℝ}
    {u : Space d → ℝ} (hK : IsBoundedConvexDomain K)
    (hu : IsFirstNeumannEigenfunction K μ₁ u) (hcont : ContinuousOn u (closure K)) :
    (∃ x ∈ closure K, u x = maxOn (closure K) u) ∧
    (∃ x ∈ frontier K, u x = maxOn (frontier K) u) ∧
    0 < maxOn (frontier K) u ∧ 1 ≤ HS K u := by
  obtain ⟨hpos, hratio, hfrontier, hclosure⟩ :=
    source_ratio_basics (by omega : 0 < d) hK hu hcont
  exact ⟨hclosure, hfrontier, hpos, hratio⟩

/-- Theorem 1.2. For every η > 0 and every sufficiently large d there are a bounded convex
domain K ⊆ ℝᵈ, whose first nonzero Neumann eigenvalue μ₁ is simple, and an eigenfunction u
for μ₁ that is continuous on K̄ and satisfies HS(K,u) > √e − η. -/
theorem ratio_lower_bound (η : ℝ) (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ (K : Set (Space d)) (μ₁ : ℝ) (u : Space d → ℝ),
      IsBoundedConvexDomain K ∧
      IsSimpleFirstNeumannEigenfunction K μ₁ u ∧
      ContinuousOn u (closure K) ∧
      HS K u > Real.sqrt (Real.exp 1) - η := by
  exact analytic_lower_conclusion η hη

/-- Theorem 1.3. For every η > 0 and every sufficiently large d, every hot spots ratio in
dimension d is less than √e + η. -/
theorem ratio_upper_bound (η : ℝ) (hη : 0 < η) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (K : Set (Space d)) (μ₁ : ℝ) (u : Space d → ℝ),
      IsBoundedConvexDomain K →
      IsFirstNeumannEigenfunction K μ₁ u →
      ContinuousOn u (closure K) →
      HS K u < Real.sqrt (Real.exp 1) + η := by
  obtain ⟨d₀, h⟩ := eventually_atTop.mp
    ((GaussianUpper.eventually_upper hη).and
      (GaussianUpper.eventually_supremum_bounds (show (1 : ℝ) < 2 by norm_num)))
  refine ⟨d₀, fun d hd K μ₁ u hK hu hcont => ?_⟩
  obtain ⟨hlt, hbdd, -⟩ := h d hd
  have hle : HS K u ≤ C_cvx d := le_csSup hbdd ⟨K, μ₁, u, hK, hu, hcont, rfl⟩
  exact hle.trans_lt hlt

/-- Corollary 1.4. The hot spots constants of convex domains tend to √e as d → ∞. -/
theorem constant_limit :
    Tendsto C_cvx atTop (𝓝 (Real.sqrt (Real.exp 1))) := by
  exact GaussianUpper.limit_of_lower_conclusion analytic_lower_conclusion

end HotSpots

#print axioms HotSpots.ratio_well_defined
#print axioms HotSpots.ratio_lower_bound
#print axioms HotSpots.ratio_upper_bound
#print axioms HotSpots.constant_limit
