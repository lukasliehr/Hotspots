import HotSpots.Foundations.RegularizedHeatBounds

/-! Spatial Lipschitz bounds of the actual exponential heat family are
uniform on each compact positive shifted time strip. -/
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

theorem regularizedHeat_spatial_lipschitz (lam eps : ℝ) (f : ScalarL2 W)
    {I : Set ℝ} (hI : IsCompact I) {a : ℝ} (ha : 0 < a)
    (hshift : ∀ t ∈ I, a ≤ t + eps) :
    ∃ M : ℝ≥0, ∀ t ∈ I, LipschitzWith M (H lam eps t f) := by
  obtain ⟨B,hB,hLip⟩ := continuousHeatJet_strip_lipschitz W hd ho hb hc hn hL hUc hw 0 ha
  have he : Continuous (fun t : ℝ => Real.exp (lam * t)) := by fun_prop
  obtain ⟨A,hA⟩ := hI.exists_bound_of_continuousOn he.continuousOn
  let E := max 0 A
  have hE : 0 ≤ E := le_max_left _ _
  let M : ℝ≥0 := ⟨E * (B * ‖f‖), mul_nonneg hE (mul_nonneg hB (norm_nonneg f))⟩
  refine ⟨M, ?_⟩
  intro t ht
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hnorm : ‖Real.exp (lam * t)‖ ≤ E := (hA t ht).trans (le_max_right _ _)
  have hdQ := (hLip (t + eps) (hshift t ht) f).dist_le_mul x y
  change dist (Real.exp (lam * t) • Q 0 (t + eps) f x)
      (Real.exp (lam * t) • Q 0 (t + eps) f y) ≤ (E * (B * ‖f‖)) * dist x y
  rw [dist_smul₀]
  exact (mul_le_mul hnorm hdQ dist_nonneg hE).trans_eq (mul_assoc _ _ _).symm

end HotSpots.WeightedSobolev

