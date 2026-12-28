import HotSpots.Barrel.HeatLift.RegularizedHeatBounds

/-! Evaluation of the actual continuous heat derivatives at each closure
point, and uniform time Lipschitz bounds for the first derivative. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots
theorem continuousMap_eval_lipschitz {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {I : Set ℝ} {F : ℝ → C(X,ℝ)} {M : ℝ≥0} (hF : LipschitzOnWith M F I) (x : X) :
    LipschitzOnWith M (fun t => F t x) I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have he : dist (F s x) (F t x) ≤ dist (F s) (F t) := by
    simpa only [dist_eq_norm,ContinuousMap.sub_apply] using (F s - F t).norm_coe_le_norm x
  exact he.trans (hF.dist_le_mul s hs t ht)

theorem continuousMap_eval_hasDerivAt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : ℝ → C(X,ℝ)} {F' : C(X,ℝ)} {t : ℝ} (hF : HasDerivAt F F' t) (x : X) :
    HasDerivAt (fun s => F s x) (F' x) t := by
  simpa only [Function.comp_def,ContinuousMap.evalCLM_apply] using
    (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t hF

end HotSpots

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "H1" => regularizedHeatFirst W hd ho hb hc hn hL hUc hw

theorem regularizedHeatFirst_time_lipschitz (lam eps : ℝ) (f : ScalarL2 W)
    {I : Set ℝ} (hI : IsCompact I) (hcI : Convex ℝ I)
    (hpos : ∀ t ∈ I, 0 < t + eps) :
    ∃ B : ℝ≥0, LipschitzOnWith B (fun t => H1 lam eps t f) I := by
  obtain ⟨B,hB,hbound⟩ := regularizedHeatJets_compact_bound W hd ho hb hc hn hL hUc hw lam eps f hI hpos
  refine ⟨⟨B,hB⟩, hcI.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (regularizedHeatFirst_deriv W hd ho hb hc hn hL hUc hw lam (hpos t ht) f).hasDerivWithinAt) ?_⟩
  intro t ht
  exact_mod_cast (hbound t ht).2.2

end HotSpots.WeightedSobolev
