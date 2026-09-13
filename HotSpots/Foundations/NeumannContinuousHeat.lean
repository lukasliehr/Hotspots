import HotSpots.Foundations.ActualNeumannSmoothing
import HotSpots.Foundations.ClosureContinuousL2

/-! Bounded continuous representatives of the actual heat define a
linear contraction semigroup on C(closure D). -/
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

include hL hUc hw in
theorem exists_heatClosureLift (t : ℝ≥0) (ht : 0 < t) :
    ∃ T : ScalarL2 W →L[ℝ] C(closure D, ℝ),
      ∀ f, closureInput W ho hb (T f) = neumannHeat W hd ho hb hc hn t f := by
  obtain ⟨B, hB, hrep⟩ := exists_actual_neumann_closure_smoothing W hd ho hb hc hn hL hUc hw t ht
  have hex (f : ScalarL2 W) : ∃ F : C(closure D, ℝ),
      closureInput W ho hb F = neumannHeat W hd ho hb hc hn t f ∧ ‖F‖ ≤ B * ‖f‖ := by
    obtain ⟨F, hF, hFb, he⟩ := hrep f
    refine ⟨closureOfRepresentative F hF.continuousOn,
      closureOfRepresentative_input W ho hb hF.continuousOn _ he, ?_⟩
    exact (ContinuousMap.norm_le _ (mul_nonneg hB (norm_nonneg f))).mpr fun x => hFb x x.property
  choose T hT hbound using hex
  let A : ScalarL2 W →ₗ[ℝ] C(closure D, ℝ) :=
    { toFun := T
      map_add' := by
        intro f g
        apply closureInput_injective W ho hb
        rw [map_add, hT, hT, hT, map_add]
      map_smul' := by
        intro c f
        apply closureInput_injective W ho hb
        rw [map_smul, hT, hT, map_smul]
        rfl }
  exact ⟨A.mkContinuous B hbound, hT⟩

def heatClosureLift (t : ℝ≥0) (ht : 0 < t) : ScalarL2 W →L[ℝ] C(closure D, ℝ) :=
  (exists_heatClosureLift W hd ho hb hc hn hL hUc hw t ht).choose

theorem heatClosureLift_input (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    closureInput W ho hb (heatClosureLift W hd ho hb hc hn hL hUc hw t ht f) =
      neumannHeat W hd ho hb hc hn t f :=
  (exists_heatClosureLift W hd ho hb hc hn hL hUc hw t ht).choose_spec f

def continuousNeumannHeat (t : ℝ≥0) : C(closure D, ℝ) →L[ℝ] C(closure D, ℝ) := by
  classical
  exact if ht : 0 < t then
    (heatClosureLift W hd ho hb hc hn hL hUc hw t ht).comp (closureInput W ho hb)
  else ContinuousLinearMap.id ℝ _

theorem continuousNeumannHeat_input (t : ℝ≥0) (f : C(closure D, ℝ)) :
    closureInput W ho hb (continuousNeumannHeat W hd ho hb hc hn hL hUc hw t f) =
      neumannHeat W hd ho hb hc hn t (closureInput W ho hb f) := by
  classical
  by_cases ht : 0 < t
  · simp only [continuousNeumannHeat, dif_pos ht, ContinuousLinearMap.comp_apply, heatClosureLift_input]
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    simp [continuousNeumannHeat, neumannHeat_zero]

theorem continuousNeumannHeat_zero :
    continuousNeumannHeat W hd ho hb hc hn hL hUc hw 0 = ContinuousLinearMap.id ℝ _ := by
  classical
  simp [continuousNeumannHeat]

theorem continuousNeumannHeat_semigroup (t s : ℝ≥0) (f : C(closure D, ℝ)) :
    continuousNeumannHeat W hd ho hb hc hn hL hUc hw (t + s) f =
      continuousNeumannHeat W hd ho hb hc hn hL hUc hw t
        (continuousNeumannHeat W hd ho hb hc hn hL hUc hw s f) := by
  apply closureInput_injective W ho hb
  rw [continuousNeumannHeat_input, continuousNeumannHeat_input, continuousNeumannHeat_input,
    neumannHeat_semigroup]

theorem continuousNeumannHeat_norm_le (t : ℝ≥0) (f : C(closure D, ℝ)) :
    ‖continuousNeumannHeat W hd ho hb hc hn hL hUc hw t f‖ ≤ ‖f‖ := by
  apply (closureInput_norm_iff W ho hb _ (norm_nonneg f)).mp
  rw [continuousNeumannHeat_input]
  exact neumannHeat_ae_norm_le W hd ho hb hc hn t _ ‖f‖ (closureInput_norm_le W ho hb f)

theorem continuousNeumannHeat_order (t : ℝ≥0) (f g : C(closure D, ℝ))
    (hfg : ∀ x, f x ≤ g x) :
    ∀ x, continuousNeumannHeat W hd ho hb hc hn hL hUc hw t f x ≤
      continuousNeumannHeat W hd ho hb hc hn hL hUc hw t g x := by
  apply (closureInput_order_iff W ho hb _ _).mp
  rw [continuousNeumannHeat_input, continuousNeumannHeat_input]
  exact neumannHeat_order W hd ho hb hc hn t _ _ ((closureInput_order_iff W ho hb f g).mpr hfg)

theorem continuousNeumannHeat_const (t : ℝ≥0) (c : ℝ) :
    continuousNeumannHeat W hd ho hb hc hn hL hUc hw t (ContinuousMap.const (closure D) c) =
      ContinuousMap.const (closure D) c := by
  apply closureInput_injective W ho hb
  rw [continuousNeumannHeat_input, closureInput_const, neumannHeat_constant]

end HotSpots.WeightedSobolev
