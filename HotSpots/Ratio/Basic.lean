import HotSpots.Definitions

/-! Basic facts on bounded convex domains and on the maxima in the hot spots ratio. -/

noncomputable section
open MeasureTheory Set

namespace HotSpots.DomainBasics

theorem domain_connected {d : ℕ} {K : Set (Space d)}
    (hK : IsBoundedConvexDomain K) : IsConnected K :=
  hK.2.2.2.isConnected hK.1

theorem closure_compact {d : ℕ} {K : Set (Space d)}
    (hK : IsBoundedConvexDomain K) : IsCompact (closure K) :=
  hK.2.2.1.isCompact_closure

theorem frontier_compact {d : ℕ} {K : Set (Space d)}
    (hK : IsBoundedConvexDomain K) : IsCompact (frontier K) :=
  (closure_compact hK).of_isClosed_subset isClosed_frontier frontier_subset_closure

theorem frontier_nonempty {d : ℕ} {K : Set (Space (d + 1))}
    (hK : IsBoundedConvexDomain K) : (frontier K).Nonempty := by
  apply nonempty_frontier_iff.mpr
  refine ⟨hK.1, ?_⟩
  intro heq
  have h : Bornology.IsBounded (Set.univ : Set (Space (d + 1))) := heq ▸ hK.2.2.1
  exact NormedSpace.unbounded_univ ℝ (Space (d + 1)) h

theorem maxOn_attained {d : ℕ} {S : Set (Space d)} {u : Space d → ℝ}
    (hS : IsCompact S) (hne : S.Nonempty) (hu : ContinuousOn u S) :
    ∃ x ∈ S, u x = maxOn S u := by
  exact (hS.image_of_continuousOn hu).sSup_mem (hne.image u)

theorem maxOn_isLUB {d : ℕ} {S : Set (Space d)} {u : Space d → ℝ}
    (hS : IsCompact S) (hne : S.Nonempty) (hu : ContinuousOn u S) :
    IsLUB (u '' S) (maxOn S u) :=
  (hS.image_of_continuousOn hu).isLUB_sSup (hne.image u)

theorem closure_max_attained {d : ℕ} {K : Set (Space d)} {u : Space d → ℝ}
    (hK : IsBoundedConvexDomain K) (hu : ContinuousOn u (closure K)) :
    ∃ x ∈ closure K, u x = maxOn (closure K) u :=
  maxOn_attained (closure_compact hK) (hK.1.mono subset_closure) hu

theorem frontier_max_attained {d : ℕ} {K : Set (Space (d + 1))}
    {u : Space (d + 1) → ℝ} (hK : IsBoundedConvexDomain K)
    (hu : ContinuousOn u (closure K)) :
    ∃ x ∈ frontier K, u x = maxOn (frontier K) u :=
  maxOn_attained (frontier_compact hK) (frontier_nonempty hK)
    (hu.mono frontier_subset_closure)

theorem continuous_representatives_agree {d : ℕ} {K : Set (Space d)}
    {u v : Space d → ℝ} (hK : IsOpen K)
    (hu : ContinuousOn u (closure K)) (hv : ContinuousOn v (closure K))
    (hae : u =ᵐ[volume.restrict K] v) : EqOn u v (closure K) := by
  have h : EqOn u v K := Measure.eqOn_open_of_ae_eq hae hK
    (hu.mono subset_closure) (hv.mono subset_closure)
  exact h.of_subset_closure hu hv subset_closure (Subset.refl _)

theorem HS_independent_of_representative {d : ℕ} {K : Set (Space d)}
    {u v : Space d → ℝ} (hK : IsOpen K)
    (hu : ContinuousOn u (closure K)) (hv : ContinuousOn v (closure K))
    (hae : u =ᵐ[volume.restrict K] v) : HS K u = HS K v := by
  have hc := continuous_representatives_agree hK hu hv hae
  have hb := hc.mono frontier_subset_closure
  simp only [HS, maxOn, Set.image_congr hc, Set.image_congr hb]

theorem H1_product_integrable {d : ℕ} {K : Set (Space d)}
    {u v : Space d → ℝ} {Du Dv : Space d → Space d}
    (hu : HasH1Gradient K u Du) (hv : HasH1Gradient K v Dv) :
    Integrable (fun x => u x * v x) (volume.restrict K) := by
  exact hu.1.integrable_mul hv.1

theorem eigenfunction_energy_identity {d : ℕ} {K : Set (Space d)}
    {μ : ℝ} {u : Space d → ℝ} (hu : IsNeumannEigenfunction K μ u) :
    ∃ Du : Space d → Space d, HasH1Gradient K u Du ∧
      (∫ x in K, inner ℝ (Du x) (Du x)) = μ * (∫ x in K, u x * u x) := by
  obtain ⟨_, Du, hDu, hweak⟩ := hu
  exact ⟨Du, hDu, hweak u Du hDu⟩

theorem zero_is_not_eigenfunction {d : ℕ} (K : Set (Space d)) (μ : ℝ) :
    ¬ IsNeumannEigenfunction K μ (fun _ => 0) := by
  intro hu
  simpa using hu.1

/-- Demonstrates why boundedness of the set of ratios matters for the real supremum. -/
theorem unbounded_ratios_default (d : ℕ) (h : ¬ BddAbove (convexHotSpotsRatios d)) :
    C_cvx d = 0 :=
  Real.sSup_of_not_bddAbove h

end HotSpots.DomainBasics

