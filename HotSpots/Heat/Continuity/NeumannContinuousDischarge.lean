import HotSpots.Heat.Continuity.NeumannContinuousJetBounds

/-! The complete continuous heat discharge, with compactness and finite
measure constructed from boundedness of the actual domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))

theorem actual_continuous_neumann_realization :
    letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hb.isCompact_closure
    letI : IsFiniteMeasure (volume.restrict D) :=
      ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
    let T := continuousNeumannHeat W hd ho hb hc hn hL hUc hw
    let Q := continuousHeatJet W hd ho hb hc hn hL hUc hw
    (T 0 = ContinuousLinearMap.id ℝ _) ∧
    (∀ s t : ℝ≥0, ∀ f, T (s + t) f = T s (T t f)) ∧
    (∀ t : ℝ≥0, ∀ f, closureInput W ho hb (T t f) =
      neumannHeat W hd ho hb hc hn t (closureInput W ho hb f)) ∧
    (∀ t : ℝ≥0, ∀ f, ‖T t f‖ ≤ ‖f‖) ∧
    (∀ t : ℝ≥0, ∀ f g : C(closure D, ℝ), (∀ x, f x ≤ g x) → ∀ x, T t f x ≤ T t g x) ∧
    (∀ t : ℝ≥0, ∀ c : ℝ, T t (ContinuousMap.const (closure D) c) =
      ContinuousMap.const (closure D) c) ∧
    (∀ f, Tendsto (fun t : ℝ≥0 => T t f) (𝓝 0) (𝓝 f)) ∧
    (∀ f, Continuous (fun p : ℝ≥0 × closure D => T p.1 f p.2)) ∧
    (∀ f : ScalarL2 W,
      (∀ k : ℕ, ∀ t : ℝ, 0 < t →
        HasDerivAt (fun r => Q k r f) (Q (k + 1) t f) t) ∧
      (∀ t : ℝ≥0, ∀ ht : 0 < t,
        closureInput W ho hb (Q 0 t f) = neumannHeat W hd ho hb hc hn t f) ∧
      (∀ k : ℕ, ∀ s : ℝ, 0 < s →
        ∃ B M : ℝ, ∃ hM : 0 ≤ M, 0 ≤ B ∧ ∀ t : ℝ, s ≤ t →
          ‖Q k t f‖ ≤ B * ‖f‖ ∧
          LipschitzWith ⟨M * ‖f‖, mul_nonneg hM (norm_nonneg f)⟩ (Q k t f)) ∧
      (∀ k : ℕ, ∀ t : ℝ, 0 < t →
        ∃ u : graph W, scalarMap W u = closureInput W ho hb (Q k t f) ∧
          ∀ v : graph W, energy W u v =
            -inner ℝ (closureInput W ho hb (Q (k + 1) t f)) (scalarMap W v))) := by
  letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  exact ⟨continuousNeumannHeat_zero W hd ho hb hc hn hL hUc hw,
    continuousNeumannHeat_semigroup W hd ho hb hc hn hL hUc hw,
    continuousNeumannHeat_input W hd ho hb hc hn hL hUc hw,
    continuousNeumannHeat_norm_le W hd ho hb hc hn hL hUc hw,
    continuousNeumannHeat_order W hd ho hb hc hn hL hUc hw,
    continuousNeumannHeat_const W hd ho hb hc hn hL hUc hw,
    continuousNeumannHeat_tendsto_zero W hd ho hb hc hn hL hUc hw,
    continuousNeumannHeat_joint W hd ho hb hc hn hL hUc hw,
    actual_neumann_positive_time_derivatives W hd ho hb hc hn hL hUc hw⟩

end HotSpots.WeightedSobolev
