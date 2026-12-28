import HotSpots.Wings.SpectralLimit.WingCoreCorrelation

/-! Positive core correlation fixes the signed subsequential limit and yields full-family core L2 convergence. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n))

theorem oriented_core_tendsto {lam : ℝ} {u : graph V}
    (hs : SpectralLimit hc hm hM hn hE V lam u) (hnu : ‖scalarMap V u‖ = 1)
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hF : ∀ ell, IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) (F ell))
    (hunit : ∀ ell, (∫ z, scalarMap (weight hc hm hM hn hE ell) (F ell) z ^ 2 ∂probability hc hm hM hn hE ell) = 1)
    (hcorr : ∀ᶠ ell : ℝ in atTop, 0 < inner ℝ (scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell))) (scalarMap V u)) :
    Tendsto (fun ell => scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell))) atTop (𝓝 (scalarMap V u)) := by
  apply tendsto_of_subseq_tendsto
  intro e heℓ
  obtain ⟨φ, hφ, hsign⟩ := hs.signed e heℓ (fun j => F (e j)) (fun j => hF (e j)) (fun j => hunit (e j))
  rcases hsign with h | h
  · exact ⟨φ, h⟩
  · have ht : Tendsto (fun j => inner ℝ (scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (e (φ j)))))
        (scalarMap V u)) atTop (𝓝 (-1 : ℝ)) := by
      simpa only [inner_neg_left, real_inner_self_eq_norm_sq, hnu, one_pow] using Tendsto.inner (𝕜 := ℝ) h (tendsto_const_nhds (x := scalarMap V u))
    have hnonneg : 0 ≤ (-1 : ℝ) := le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (((heℓ.comp hφ.tendsto_atTop).eventually hcorr).mono fun _ hx => hx.le)
    norm_num at hnonneg

end HotSpots.Wing
