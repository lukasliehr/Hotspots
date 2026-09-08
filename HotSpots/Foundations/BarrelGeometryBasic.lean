import HotSpots.Definitions

/-! Open and closed barrels over a bounded convex base, with a continuous concave radius. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped Topology

namespace HotSpots.Barrel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def openBarrel (D : Set E) (R : E → ℝ) : Set (E × F) :=
  {z | z.1 ∈ D ∧ ‖z.2‖ < R z.1}

def closedBarrel (D : Set E) (R : E → ℝ) : Set (E × F) :=
  {z | z.1 ∈ closure D ∧ ‖z.2‖ ≤ R z.1}

variable {D : Set E} {R : E → ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem openBarrel_nonempty (hn : D.Nonempty) (hpos : ∀ x ∈ closure D, 0 < R x) :
    (openBarrel (F := F) D R).Nonempty := by
  obtain ⟨x, hx⟩ := hn
  exact ⟨(x, 0), hx, by simpa only [norm_zero] using hpos x (subset_closure hx)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem openBarrel_isOpen (ho : IsOpen D) (hR : ContinuousOn R (closure D)) :
    IsOpen (openBarrel (F := F) D R) := by
  have hc : ContinuousOn (fun z : E × F => ‖z.2‖ - R z.1) (Prod.fst ⁻¹' D) :=
    continuous_snd.norm.continuousOn.sub ((hR.mono subset_closure).comp continuousOn_fst Subset.rfl)
  have h := hc.isOpen_inter_preimage (ho.preimage continuous_fst) (isOpen_Iio (a := (0 : ℝ)))
  convert h using 1
  ext z
  simp [openBarrel, sub_neg]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem closedBarrel_isClosed (hR : ContinuousOn R (closure D)) :
    IsClosed (closedBarrel (F := F) D R) :=
  (isClosed_closure.preimage continuous_fst).isClosed_le continuous_snd.norm.continuousOn
    (hR.comp continuousOn_fst Subset.rfl)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem openBarrel_subset_closedBarrel : openBarrel (F := F) D R ⊆ closedBarrel D R :=
  fun _ hz => ⟨subset_closure hz.1, hz.2.le⟩

theorem openBarrel_convex (hc : Convex ℝ D) (hR : ConcaveOn ℝ (closure D) R) :
    Convex ℝ (openBarrel (F := F) D R) := by
  apply convex_iff_forall_pos.mpr
  intro z hz w hw a b ha hb hab
  refine ⟨hc hz.1 hw.1 ha.le hb.le hab, ?_⟩
  change ‖a • z.2 + b • w.2‖ < R (a • z.1 + b • w.1)
  calc
    _ ≤ ‖a • z.2‖ + ‖b • w.2‖ := norm_add_le _ _
    _ = a * ‖z.2‖ + b * ‖w.2‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    _ < a * R z.1 + b * R w.1 := add_lt_add
      (mul_lt_mul_of_pos_left hz.2 ha) (mul_lt_mul_of_pos_left hw.2 hb)
    _ ≤ _ := hR.2 (subset_closure hz.1) (subset_closure hw.1) ha.le hb.le hab

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem closedBarrel_bounded [ProperSpace E] (hb : Bornology.IsBounded D)
    (hR : ContinuousOn R (closure D)) : Bornology.IsBounded (closedBarrel (F := F) D R) := by
  obtain ⟨A, hA⟩ := hb.closure.exists_norm_le
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hR
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max A B, fun z hz => ?_⟩
  rw [Prod.norm_def]
  apply max_le
  · exact (hA z.1 hz.1).trans (le_max_left _ _)
  · exact (hz.2.trans ((le_abs_self _).trans (hB z.1 hz.1))).trans (le_max_right _ _)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem openBarrel_bounded [ProperSpace E] (hb : Bornology.IsBounded D)
    (hR : ContinuousOn R (closure D)) : Bornology.IsBounded (openBarrel (F := F) D R) :=
  (closedBarrel_bounded hb hR).subset openBarrel_subset_closedBarrel

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem radius_bounds [ProperSpace E] (hb : Bornology.IsBounded D) (hn : D.Nonempty)
    (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ closure D, 0 < R x) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x ∈ closure D, m ≤ R x ∧ R x ≤ M := by
  obtain ⟨a, ha, hmin⟩ := hb.isCompact_closure.exists_isMinOn hn.closure hR
  obtain ⟨b, hb, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hn.closure hR
  exact ⟨R a, R b, hpos a ha, fun x hx => ⟨hmin hx, hmax hx⟩⟩

end HotSpots.Barrel
