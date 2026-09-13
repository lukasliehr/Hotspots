import HotSpots.Foundations.RegularizedNeumannHeat

/-! Uniform bounds and time Lipschitz continuity of the actual regularized
heat on compact strips lying strictly after its shifted initial time. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "Q" => continuousHeatJet W hd ho hb hc hn hL hUc hw
local notation "H" => regularizedHeat W hd ho hb hc hn hL hUc hw
local notation "H1" => regularizedHeatFirst W hd ho hb hc hn hL hUc hw
local notation "H2" => regularizedHeatSecond W hd ho hb hc hn hL hUc hw

theorem regularizedHeatJets_continuousOn (lam eps : ℝ) (f : ScalarL2 W)
    {I : Set ℝ} (hpos : ∀ t ∈ I, 0 < t + eps) :
    ContinuousOn (fun t => H lam eps t f) I ∧
    ContinuousOn (fun t => H1 lam eps t f) I ∧
    ContinuousOn (fun t => H2 lam eps t f) I := by
  have hq (k : ℕ) : ContinuousOn (fun t => Q k (t + eps) f) I := by
    intro t ht
    exact (HasDerivAt.comp_add_const t eps
      (continuousHeatJet_deriv W hd ho hb hc hn hL hUc hw k (hpos t ht) f)).continuousAt.continuousWithinAt
  have he : Continuous (fun t : ℝ => Real.exp (lam * t)) := by fun_prop
  refine ⟨he.continuousOn.smul (hq 0), ?_, ?_⟩
  · exact he.continuousOn.smul (((hq 0).const_smul lam).add (hq 1))
  · exact he.continuousOn.smul
      ((((hq 0).const_smul (lam ^ 2)).add ((hq 1).const_smul (2 * lam))).add (hq 2))

theorem regularizedHeatJets_compact_bound (lam eps : ℝ) (f : ScalarL2 W)
    {I : Set ℝ} (hI : IsCompact I) (hpos : ∀ t ∈ I, 0 < t + eps) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ I,
      ‖H lam eps t f‖ ≤ B ∧ ‖H1 lam eps t f‖ ≤ B ∧ ‖H2 lam eps t f‖ ≤ B := by
  obtain ⟨h0,h1,h2⟩ := regularizedHeatJets_continuousOn W hd ho hb hc hn hL hUc hw lam eps f hpos
  obtain ⟨B0,hB0⟩ := hI.exists_bound_of_continuousOn h0
  obtain ⟨B1,hB1⟩ := hI.exists_bound_of_continuousOn h1
  obtain ⟨B2,hB2⟩ := hI.exists_bound_of_continuousOn h2
  refine ⟨max 0 (max B0 (max B1 B2)), le_max_left _ _, ?_⟩
  intro t ht
  exact ⟨(hB0 t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hB1 t ht).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (hB2 t ht).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

theorem regularizedHeat_time_lipschitz (lam eps : ℝ) (f : ScalarL2 W)
    {I : Set ℝ} (hI : IsCompact I) (hcI : Convex ℝ I)
    (hpos : ∀ t ∈ I, 0 < t + eps) :
    ∃ B : ℝ≥0, LipschitzOnWith B (fun t => H lam eps t f) I := by
  obtain ⟨B,hB,hbound⟩ := regularizedHeatJets_compact_bound W hd ho hb hc hn hL hUc hw lam eps f hI hpos
  refine ⟨⟨B,hB⟩, hcI.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (regularizedHeat_deriv W hd ho hb hc hn hL hUc hw lam (hpos t ht) f).hasDerivWithinAt) ?_⟩
  intro t ht
  exact_mod_cast (hbound t ht).2.1

end HotSpots.WeightedSobolev

