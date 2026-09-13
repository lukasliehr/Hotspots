import HotSpots.Foundations.NeumannContinuousJoint
import HotSpots.Foundations.NeumannHeatJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! All positive-time derivatives of actual Neumann heat are continuous
on the closed domain, with uniform positive-strip bounds. -/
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

def continuousHeatJet (k : ℕ) (t : ℝ) (f : ScalarL2 W) : C(closure D, ℝ) := by
  classical
  exact if ht : 0 < t then S ⟨t / 2, (half_pos ht).le⟩ (half_pos ht) (J k (t / 2) f) else 0

local notation "Q" => continuousHeatJet W hd ho hb hc hn hL hUc hw

theorem continuousHeatJet_input (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    closureInput W ho hb (Q k t f) = J k t f := by
  classical
  simp only [continuousHeatJet, dif_pos ht]
  have he := heatClosureLift_input W hd ho hb hc hn hL hUc hw
    (⟨t / 2, (half_pos ht).le⟩ : ℝ≥0) (half_pos ht) (J k (t / 2) f)
  apply he.trans
  have hs : neumannHeat W hd ho hb hc hn
      (⟨t / 2, (half_pos ht).le⟩ : ℝ≥0) (J k (t / 2) f) = J k (t / 2 + t / 2) f :=
    neumannHeatJet_semigroup W hd ho hb hc hn k
      (⟨t / 2, (half_pos ht).le⟩ : ℝ≥0) (half_pos ht) f
  simpa only [add_halves] using hs

theorem continuousHeatJet_fixed (k : ℕ) (a : ℝ≥0) (ha : 0 < a)
    {t : ℝ} (hat : (a : ℝ) < t) (f : ScalarL2 W) :
    Q k t f = S a ha (J k (t - a) f) := by
  apply closureInput_injective W ho hb
  rw [continuousHeatJet_input W hd ho hb hc hn hL hUc hw k ((show 0 < (a : ℝ) from ha).trans hat),
    heatClosureLift_input, neumannHeatJet_semigroup W hd ho hb hc hn k a (sub_pos.mpr hat)]
  congr 1
  ring

theorem continuousHeatJet_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    HasDerivAt (fun r => Q k r f) (Q (k + 1) t f) t := by
  let a : ℝ≥0 := ⟨t / 2, (half_pos ht).le⟩
  have ha : 0 < a := half_pos ht
  have hat : (a : ℝ) < t := half_lt_self ht
  have he : (fun r => Q k r f) =ᶠ[𝓝 t] (fun r => S a ha (J k (r - a) f)) := by
    filter_upwards [eventually_gt_nhds hat] with r hr
    exact continuousHeatJet_fixed W hd ho hb hc hn hL hUc hw k a ha hr f
  have hj : HasDerivAt (fun r : ℝ => J k (r - a) f) (J (k + 1) (t - a) f) t := by
    exact HasDerivAt.comp_sub_const t (a : ℝ)
      (neumannHeatJet_deriv W hd ho hb hc hn k (sub_pos.mpr hat) f)
  have h := ((S a ha).hasFDerivAt.comp_hasDerivAt t hj).congr_of_eventuallyEq he
  rw [← continuousHeatJet_fixed W hd ho hb hc hn hL hUc hw (k + 1) a ha hat f] at h
  exact h

theorem continuousHeatJet_iteratedDeriv (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    iteratedDeriv k (fun r => Q 0 r f) t = Q k t f := by
  induction k generalizing t with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    have he : iteratedDeriv k (fun r => Q 0 r f) =ᶠ[𝓝 t] (fun r => Q k r f) := by
      filter_upwards [eventually_gt_nhds ht] with r hr
      exact ih hr
    rw [iteratedDeriv_succ, he.deriv_eq,
      (continuousHeatJet_deriv W hd ho hb hc hn hL hUc hw k ht f).deriv]

theorem continuousHeatJet_zero (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    Q 0 t f = S t ht f := by
  apply closureInput_injective W ho hb
  exact (continuousHeatJet_input W hd ho hb hc hn hL hUc hw 0
    (show 0 < (t : ℝ) from ht) f).trans
    ((neumannHeatJet_zero W hd ho hb hc hn t ht f).trans
      (heatClosureLift_input W hd ho hb hc hn hL hUc hw t ht f).symm)

theorem continuousHeatJet_strip_bound (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, s ≤ t → ∀ f : ScalarL2 W, ‖Q k t f‖ ≤ B * ‖f‖ := by
  let a : ℝ≥0 := ⟨s / 2, (half_pos hs).le⟩
  have ha : 0 < a := half_pos hs
  let B := ‖S a ha‖ * polynomialBound k (s / 2)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (norm_nonneg (S a ha)) (polynomialBound_nonneg k (half_pos hs))
  refine ⟨B, hB, ?_⟩
  intro t hst f
  have hat : (a : ℝ) < t := (half_lt_self hs).trans_le hst
  rw [continuousHeatJet_fixed W hd ho hb hc hn hL hUc hw k a ha hat]
  apply ((S a ha).le_opNorm _).trans
  have htime : s / 2 ≤ t - (a : ℝ) := by change s / 2 ≤ t - s / 2; linarith
  simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_left
    (neumannHeatJet_norm_le W hd ho hb hc hn k (half_pos hs) htime f) (norm_nonneg (S a ha))

theorem continuousHeatJet_weak (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    ∃ u : graph W, scalarMap W u = closureInput W ho hb (Q k t f) ∧
      ∀ v : graph W, energy W u v =
        -inner ℝ (closureInput W ho hb (Q (k + 1) t f)) (scalarMap W v) := by
  refine ⟨neumannHeatJetLift W hd ho hb hc hn k t f, ?_, ?_⟩
  · rw [continuousHeatJet_input W hd ho hb hc hn hL hUc hw k ht,
      neumannHeatJetLift_scalar W hd ho hb hc hn k ht]
  · intro v
    rw [continuousHeatJet_input W hd ho hb hc hn hL hUc hw (k + 1) ht]
    exact neumannHeatJetLift_weak W hd ho hb hc hn k ht f v

end HotSpots.WeightedSobolev
