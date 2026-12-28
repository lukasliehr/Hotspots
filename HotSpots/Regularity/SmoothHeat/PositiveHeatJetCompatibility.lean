import HotSpots.Regularity.SmoothHeat.LocalWeightHeatCompatibility

/-! Compatible finite extensions have the same actual joint derivatives
through their common order on every positive-time closure slice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots
variable {d K L j : ℕ} {D : Set (Space d)} {F G : ℝ × Space d → ℝ}

theorem positive_cylinder_jet_slice_continuous
    (hF : ContDiffOn ℝ K F {p | 0 < p.1}) (hj : j ≤ K) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x => iteratedFDeriv ℝ j F (t, x)) := by
  have hC : IsOpen {p : ℝ × Space d | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (((hF (t, x) ht).contDiffAt (hC.mem_nhds ht)).continuousAt_iteratedFDeriv
    (by exact_mod_cast hj)).comp (continuous_const.prodMk continuous_id).continuousAt

theorem positive_cylinder_jets_agree (hD : IsOpen D)
    (hF : ContDiffOn ℝ K F {p | 0 < p.1}) (hG : ContDiffOn ℝ L G {p | 0 < p.1})
    (hjK : j ≤ K) (hjL : j ≤ L)
    (he : EqOn F G (Ioi 0 ×ˢ closure D)) {t : ℝ} (ht : 0 < t) :
    EqOn (fun x => iteratedFDeriv ℝ j F (t, x))
      (fun x => iteratedFDeriv ℝ j G (t, x)) (closure D) := by
  have hi : EqOn (fun x => iteratedFDeriv ℝ j F (t, x))
      (fun x => iteratedFDeriv ℝ j G (t, x)) D := by
    intro x hx
    have hfg : F =ᶠ[𝓝 (t, x)] G :=
      (((isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).prod hD).eventually_mem
        (show (t, x) ∈ Ioi 0 ×ˢ D from ⟨ht, hx⟩)).mono
        (fun p hp => he ⟨hp.1, subset_closure hp.2⟩)
    exact (hfg.iteratedFDeriv ℝ j).eq_of_nhds
  exact hi.closure (positive_cylinder_jet_slice_continuous hF hjK ht)
    (positive_cylinder_jet_slice_continuous hG hjL ht)

theorem positive_cylinder_jets_bounded (hb : Bornology.IsBounded D)
    (hF : ContDiffOn ℝ K F {p | 0 < p.1}) (hj : j ≤ K)
    {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ closure D,
      ‖iteratedFDeriv ℝ j F (t, x)‖ ≤ C := by
  have hP : IsOpen {p : ℝ × Space d | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hc : IsCompact (Icc a b ×ˢ closure D) := isCompact_Icc.prod hb.isCompact_closure
  have hcont : ContinuousOn (iteratedFDeriv ℝ j F) (Icc a b ×ˢ closure D) := by
    intro p hp
    have hpos : 0 < p.1 := lt_of_lt_of_le ha hp.1.1
    exact (((hF p hpos).contDiffAt (hP.mem_nhds hpos)).continuousAt_iteratedFDeriv
      (by exact_mod_cast hj)).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hcont
  exact ⟨C, fun t ht x hx => hC (t, x) ⟨ht, hx⟩⟩

theorem exists_compatible_positive_jets (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hext : ∀ K : ℕ, ∃ G : ℝ × Space d → ℝ,
      ContDiffOn ℝ K G {p | 0 < p.1} ∧ EqOn G F (Ioi 0 ×ˢ closure D)) :
    ∃ J : (j : ℕ) → ℝ × Space d →
        ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × Space d) ℝ,
      (∀ j, ContinuousOn (J j) (Ioi 0 ×ˢ closure D)) ∧
      (∀ K : ℕ, ∃ G : ℝ × Space d → ℝ,
        ContDiffOn ℝ K G {p | 0 < p.1} ∧ EqOn G F (Ioi 0 ×ˢ closure D) ∧
          ∀ j ≤ K, EqOn (iteratedFDeriv ℝ j G) (J j) (Ioi 0 ×ˢ closure D)) ∧
      (∀ (j : ℕ) (a b : ℝ), 0 < a → ∃ C : ℝ,
        ∀ t ∈ Icc a b, ∀ x ∈ closure D, ‖J j (t, x)‖ ≤ C) := by
  classical
  choose G hG heG using hext
  let J := fun j => iteratedFDeriv ℝ j (G j)
  have hP : IsOpen {p : ℝ × Space d | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  refine ⟨J, ?_, ?_, ?_⟩
  · intro j p hp
    exact (((hG j p hp.1).contDiffAt (hP.mem_nhds hp.1)).continuousAt_iteratedFDeriv
      le_rfl).continuousWithinAt
  · intro K
    refine ⟨G K, hG K, heG K, ?_⟩
    intro j hj p hp
    exact positive_cylinder_jets_agree hD (hG K) (hG j) hj (le_refl j)
      ((heG K).trans (heG j).symm) hp.1 hp.2
  · intro j a b ha
    exact positive_cylinder_jets_bounded hb (hG j) (le_refl j) ha

end HotSpots
