import HotSpots.Definitions

/-! The gauge of a convex neighborhood of zero, with no symmetry assumption. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace HotSpots.ConvexExhaustion

variable {d : ℕ} {D : Set (Space d)} {r : ℝ≥0} {R : ℝ}

theorem gauge_absorbent (hr : 0 < r) (hinner : ball (0 : Space d) r ⊆ D) : Absorbent ℝ D :=
  (absorbent_ball_zero (show (0 : ℝ) < r from hr)).mono hinner

theorem gauge_convex (hc : Convex ℝ D) (hr : 0 < r) (hinner : ball (0 : Space d) r ⊆ D) :
    ConvexOn ℝ univ (gauge D) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht _
  calc
    gauge D (s • x + t • y) ≤ gauge D (s • x) + gauge D (t • y) :=
      gauge_add_le hc (gauge_absorbent hr hinner) _ _
    _ = s • gauge D x + t • gauge D y := by rw [gauge_smul_of_nonneg hs, gauge_smul_of_nonneg ht]

theorem gauge_strict_sublevel (ho : IsOpen D) (hc : Convex ℝ D)
    (hr : 0 < r) (hinner : ball (0 : Space d) r ⊆ D) : {x | gauge D x < 1} = D :=
  setOfPred_gauge_lt_one_eq_self_of_isOpen hc (hinner (mem_ball_self hr)) ho

theorem gauge_bounds (hr : 0 < r) (hR : 0 < R) (hinner : ball (0 : Space d) r ⊆ D)
    (houter : D ⊆ closedBall 0 R) (x : Space d) :
    ‖x‖ / R ≤ gauge D x ∧ gauge D x ≤ ‖x‖ / r := by
  refine ⟨le_gauge_of_subset_closedBall (gauge_absorbent hr hinner) hR.le houter, ?_⟩
  apply (le_div_iff₀ (show (0 : ℝ) < r from hr)).mpr
  simpa only [mul_comm] using (mul_gauge_le_norm (x := x) hinner)

theorem gauge_lipschitz (hc : Convex ℝ D) (hr : 0 < r) (hinner : ball (0 : Space d) r ⊆ D) :
    LipschitzWith r⁻¹ (gauge D) := hc.lipschitzWith_gauge hr hinner

end HotSpots.ConvexExhaustion
