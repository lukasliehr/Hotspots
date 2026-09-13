import HotSpots.Foundations.ExponentialHeatJets

/-! The regularized exponential heat family uses the actual Neumann heat.
Its weak equation holds for every full graph test on the original base. -/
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

def regularizedHeat (lam eps t : ℝ) (f : ScalarL2 W) : C(closure D, ℝ) :=
  HeatShift.value (fun k s => Q k s f) lam eps t

def regularizedHeatFirst (lam eps t : ℝ) (f : ScalarL2 W) : C(closure D, ℝ) :=
  HeatShift.first (fun k s => Q k s f) lam eps t

def regularizedHeatSecond (lam eps t : ℝ) (f : ScalarL2 W) : C(closure D, ℝ) :=
  HeatShift.second (fun k s => Q k s f) lam eps t

local notation "H" => regularizedHeat W hd ho hb hc hn hL hUc hw
local notation "H1" => regularizedHeatFirst W hd ho hb hc hn hL hUc hw
local notation "H2" => regularizedHeatSecond W hd ho hb hc hn hL hUc hw

theorem regularizedHeat_deriv (lam : ℝ) {eps t : ℝ} (ht : 0 < t + eps)
    (f : ScalarL2 W) : HasDerivAt (fun s => H lam eps s f) (H1 lam eps t f) t :=
  HeatShift.value_deriv (continuousHeatJet_deriv W hd ho hb hc hn hL hUc hw 0 ht f)

theorem regularizedHeatFirst_deriv (lam : ℝ) {eps t : ℝ} (ht : 0 < t + eps)
    (f : ScalarL2 W) : HasDerivAt (fun s => H1 lam eps s f) (H2 lam eps t f) t :=
  HeatShift.first_deriv (fun k _ =>
    continuousHeatJet_deriv W hd ho hb hc hn hL hUc hw k ht f)

theorem regularizedHeat_weak (lam : ℝ) {eps t : ℝ} (ht : 0 < t + eps)
    (f : ScalarL2 W) :
    ∃ u : graph W, scalarMap W u = closureInput W ho hb (H lam eps t f) ∧
      ∀ v : graph W, energy W u v =
        inner ℝ (lam • closureInput W ho hb (H lam eps t f) -
          closureInput W ho hb (H1 lam eps t f)) (scalarMap W v) := by
  obtain ⟨u, hu, hweak⟩ := continuousHeatJet_weak W hd ho hb hc hn hL hUc hw 0 ht f
  refine ⟨Real.exp (lam * t) • u, ?_, ?_⟩
  · simpa only [regularizedHeat, HeatShift.value, map_smul] using
      congrArg (fun z => Real.exp (lam * t) • z) hu
  · intro v
    have he : lam • closureInput W ho hb (H lam eps t f) -
        closureInput W ho hb (H1 lam eps t f) =
        -(Real.exp (lam * t) • closureInput W ho hb (Q 1 (t + eps) f)) := by
      simp only [regularizedHeat, regularizedHeatFirst, HeatShift.value, HeatShift.first,
        map_smul, map_add]
      module
    rw [he, inner_neg_left, real_inner_smul_left]
    change inner ℝ (gradientMap W (Real.exp (lam * t) • u)) (gradientMap W v) = _
    rw [map_smul, real_inner_smul_left]
    change Real.exp (lam * t) * energy W u v = _
    rw [hweak v]
    ring

end HotSpots.WeightedSobolev

