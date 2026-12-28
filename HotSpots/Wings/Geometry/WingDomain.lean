import HotSpots.Wings.Geometry.WingPotentialBasics

/-! The actual finite wing cylinder and an open neighborhood of its closure. -/

noncomputable section
set_option autoImplicit false
open Set Metric

namespace HotSpots.Wing

def domain (n : ℕ) (m : ℝ) : Set (Space (n + 1)) :=
  Cylinder.slab (-4 - length m) (4 + length m) (ball 0 (2 * Real.sqrt n))

def neighborhood (n : ℕ) (m : ℝ) : Set (Space (n + 1)) :=
  Cylinder.slab (-5 - length m) (5 + length m) (ball 0 (3 * Real.sqrt n))

theorem neighborhood_open (n : ℕ) (m : ℝ) : IsOpen (neighborhood n m) := Cylinder.slab_open isOpen_ball

theorem neighborhood_convex (n : ℕ) (m : ℝ) : Convex ℝ (neighborhood n m) := Cylinder.slab_convex (convex_ball _ _)

theorem neighborhood_bounded (n : ℕ) (m : ℝ) : Bornology.IsBounded (neighborhood n m) :=
  Cylinder.slab_bounded isBounded_ball

theorem closure_slab_coordinates (n : ℕ) (a b R : ℝ) :
    closure (Cylinder.slab a b (ball (0 : Space n) R)) ⊆
      Cylinder.coordinate n ⁻¹' (Icc a b ×ˢ closedBall 0 R) := by
  apply closure_minimal
  · intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ball_subset_closedBall hz.2⟩
  · exact (isClosed_Icc.prod isClosed_closedBall).preimage (Cylinder.coordinate n).continuous

theorem closure_domain_subset_neighborhood {n : ℕ} (hn : 0 < n) (m : ℝ) :
    closure (domain n m) ⊆ neighborhood n m := by
  intro z hz
  have h := closure_slab_coordinates n (-4 - length m) (4 + length m) (2 * Real.sqrt n) hz
  refine ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ?_⟩
  have hy := mem_closedBall_zero_iff.mp h.2
  apply mem_ball_zero_iff.mpr
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  linarith

theorem neighborhood_coordinates (n : ℕ) (m : ℝ) :
    MapsTo (Cylinder.coordinate n) (neighborhood n m) (compactProduct n (5 + length m)) := by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1], hz.1.2.le⟩, ball_subset_closedBall hz.2⟩

theorem core_subset_wing_neighborhood {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m) :
    closure (CorePotential.core n) ⊆ neighborhood n m := by
  intro z hz
  have h := CorePotential.closure_core_subset_neighborhood hn hz
  exact ⟨⟨by linarith [h.1.1, length_pos hm], by linarith [h.1.2, length_pos hm]⟩, h.2⟩

end HotSpots.Wing
