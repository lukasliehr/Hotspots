import HotSpots.Sobolev.Compactness.ConvexLocalVolume

/-! Translation of a bounded open convex domain to a convex neighborhood of zero. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace HotSpots.ConvexExhaustion

variable {d : ℕ}

def centered (D : Set (Space d)) (a : Space d) : Set (Space d) := (fun x => x + a) ⁻¹' D

theorem centered_convex {D : Set (Space d)} (hc : Convex ℝ D) (a : Space d) : Convex ℝ (centered D a) := by
  intro x hx y hy s t hs ht hst
  change (s • x + t • y) + a ∈ D
  have he : (s • x + t • y) + a = s • (x + a) + t • (y + a) := by
    calc
      _ = (s • x + t • y) + (s + t) • a := by rw [hst, one_smul]
      _ = _ := by rw [add_smul, smul_add, smul_add]; abel
  rw [he]
  exact hc hx hy hs ht hst

theorem exists_centered {D : Set (Space d)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty) :
    ∃ a : Space d, ∃ r : ℝ≥0, ∃ R : ℝ, 0 < r ∧ (r : ℝ) ≤ R ∧
      IsOpen (centered D a) ∧ Convex ℝ (centered D a) ∧
      ball (0 : Space d) r ⊆ centered D a ∧ centered D a ⊆ closedBall 0 R := by
  obtain ⟨a, ha, r, R, hr, hrR, hi, hoR⟩ := ConvexDomain.exists_inner_outer_balls ho hb hn
  refine ⟨a, ⟨r, hr.le⟩, R, hr, hrR, ho.preimage (continuous_id.add_const a), centered_convex hc a, ?_, ?_⟩
  · intro x hx
    change dist x 0 < r at hx
    apply hi
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hx
  · intro x hx
    have h := hoR (subset_closure hx)
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using h

end HotSpots.ConvexExhaustion
