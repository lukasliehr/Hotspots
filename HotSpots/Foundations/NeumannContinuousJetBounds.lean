import HotSpots.Foundations.NeumannContinuousJets

/-! Uniform spatial Lipschitz bounds for all positive-time heat jets
on every closed positive-time strip. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
open Spectral
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "S" => heatClosureLift W hd ho hb hc hn hL hUc hw
local notation "J" => neumannHeatJet W hd ho hb hc hn
local notation "Q" => continuousHeatJet W hd ho hb hc hn hL hUc hw

theorem exists_heatClosureLift_lipschitz (a : ℝ≥0) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : ScalarL2 W, ∀ x y : closure D,
      dist (S a ha f x) (S a ha f y) ≤ M * ‖f‖ * dist x y := by
  obtain ⟨B, hB, hrep⟩ := exists_actual_neumann_closure_smoothing W hd ho hb hc hn hL hUc hw a ha
  let M := B / Real.sqrt (2 * ((a / 2 : ℝ≥0) : ℝ))
  refine ⟨M, div_nonneg hB (Real.sqrt_nonneg _), ?_⟩
  intro f x y
  obtain ⟨F, hF, hFb, he⟩ := hrep f
  have hEq : S a ha f = closureOfRepresentative F hF.continuousOn := by
    apply closureInput_injective W ho hb
    rw [heatClosureLift_input, closureOfRepresentative_input W ho hb hF.continuousOn _ he]
  rw [hEq]
  have hh := hF.dist_le_mul x x.property y y.property
  change dist (F x) (F y) ≤
    (B * ‖f‖ / Real.sqrt (2 * ((a / 2 : ℝ≥0) : ℝ))) * dist (x : Space d) (y : Space d) at hh
  change dist (F x) (F y) ≤ M * ‖f‖ * dist x y
  simpa only [M, div_mul_eq_mul_div, Subtype.dist_eq, mul_assoc] using hh

theorem continuousHeatJet_strip_lipschitz (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, ∃ hM : 0 ≤ M, ∀ t : ℝ, s ≤ t → ∀ f : ScalarL2 W,
      LipschitzWith ⟨M * ‖f‖, mul_nonneg hM (norm_nonneg f)⟩ (Q k t f) := by
  let a : ℝ≥0 := ⟨s / 2, (half_pos hs).le⟩
  have ha : 0 < a := half_pos hs
  obtain ⟨B, hB, hbound⟩ := exists_heatClosureLift_lipschitz W hd ho hb hc hn hL hUc hw a ha
  let M := B * polynomialBound k (s / 2)
  have hM : 0 ≤ M := mul_nonneg hB (polynomialBound_nonneg k (half_pos hs))
  refine ⟨M, hM, ?_⟩
  intro t hst f
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hat : (a : ℝ) < t := (half_lt_self hs).trans_le hst
  rw [continuousHeatJet_fixed W hd ho hb hc hn hL hUc hw k a ha hat]
  have htime : s / 2 ≤ t - (a : ℝ) := by change s / 2 ≤ t - s / 2; linarith
  have hnorm := neumannHeatJet_norm_le W hd ho hb hc hn k (half_pos hs) htime f
  change dist (S a ha (J k (t - a) f) x) (S a ha (J k (t - a) f) y) ≤
    (M * ‖f‖) * dist x y
  exact (hbound (J k (t - a) f) x y).trans
    (by
      simpa only [M, mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnorm hB) (dist_nonneg (x := x) (y := y)))

theorem actual_neumann_positive_time_derivatives (f : ScalarL2 W) :
    (∀ k : ℕ, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun r => Q k r f) (Q (k + 1) t f) t) ∧
    (∀ t : ℝ≥0, ∀ ht : 0 < t,
      closureInput W ho hb (Q 0 t f) = neumannHeat W hd ho hb hc hn t f) ∧
    (∀ k : ℕ, ∀ s : ℝ, 0 < s →
      ∃ B M : ℝ, ∃ hM : 0 ≤ M, 0 ≤ B ∧
        ∀ t : ℝ, s ≤ t →
          ‖Q k t f‖ ≤ B * ‖f‖ ∧
          LipschitzWith ⟨M * ‖f‖, mul_nonneg hM (norm_nonneg f)⟩ (Q k t f)) ∧
    (∀ k : ℕ, ∀ t : ℝ, 0 < t →
      ∃ u : graph W, scalarMap W u = closureInput W ho hb (Q k t f) ∧
        ∀ v : graph W, energy W u v =
          -inner ℝ (closureInput W ho hb (Q (k + 1) t f)) (scalarMap W v)) := by
  refine ⟨fun k t ht => continuousHeatJet_deriv W hd ho hb hc hn hL hUc hw k ht f,
    ?_, ?_, fun k t ht => continuousHeatJet_weak W hd ho hb hc hn hL hUc hw k ht f⟩
  · intro t ht
    exact (continuousHeatJet_input W hd ho hb hc hn hL hUc hw 0
      (show 0 < (t : ℝ) from ht) f).trans (neumannHeatJet_zero W hd ho hb hc hn t ht f)
  · intro k s hs
    obtain ⟨B, hB, hbound⟩ := continuousHeatJet_strip_bound W hd ho hb hc hn hL hUc hw k hs
    obtain ⟨M, hM, hLip⟩ := continuousHeatJet_strip_lipschitz W hd ho hb hc hn hL hUc hw k hs
    exact ⟨B, M, hM, hB, fun t ht => ⟨hbound t ht f, hLip t ht f⟩⟩

end HotSpots.WeightedSobolev
