import HotSpots.Heat.Approximation.SmoothGaugeApproximation
import HotSpots.Heat.Approximation.ConvexSublevelBoundary

/-! The explicit smooth convex sublevels are compactly contained in the
original domain and eventually contain every compact subset. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped NNReal Topology ContDiff

namespace HotSpots.ConvexExhaustion

variable {d : ℕ} (D : Set (Space d)) {r : ℝ≥0} (hr : 0 < r)

def domain (j : ℕ) : Set (Space d) := {x | defining D hr j x < level j}

variable (hc : Convex ℝ D) (hinner : ball (0 : Space d) r ⊆ D)
include hc hinner

theorem defining_smooth (j : ℕ) : ContDiff ℝ ∞ (defining D hr j) := by
  have hn : ContDiff ℝ ∞ (fun x : Space d => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  exact (smoothedGauge_properties D hr hc hinner j).1.add (contDiff_const.mul hn)

theorem defining_convex (j : ℕ) : ConvexOn ℝ univ (defining D hr j) := by
  have hn : ConvexOn ℝ (univ : Set (Space d)) (fun x => ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun {_} _ => norm_nonneg _) 2
  exact (smoothedGauge_properties D hr hc hinner j).2.1.add
    (ConvexOn.smul (scale_pos j).le hn)

theorem defining_zero_lt (j : ℕ) : defining D hr j 0 < level j := by
  have he := (smoothedGauge_properties D hr hc hinner j).2.2 (0 : Space d)
  have hu := (abs_le.mp he).2
  simp only [gauge_zero] at hu
  have ha := scale_le_eighth j
  simp only [defining, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, level]
  linarith

theorem domain_open (j : ℕ) : IsOpen (domain D hr j) :=
  isOpen_lt (defining_smooth D hr hc hinner j).continuous continuous_const

theorem domain_convex (j : ℕ) : Convex ℝ (domain D hr j) := by
  simpa only [domain, mem_univ, true_and] using (defining_convex D hr hc hinner j).convex_lt (level j)

theorem domain_nonempty (j : ℕ) : (domain D hr j).Nonempty :=
  ⟨0, defining_zero_lt D hr hc hinner j⟩

theorem domain_closure (j : ℕ) : closure (domain D hr j) = {x | defining D hr j x ≤ level j} :=
  sublevel_closure (defining_smooth D hr hc hinner j).continuous
    (defining_convex D hr hc hinner j) (defining_zero_lt D hr hc hinner j)

theorem domain_frontier (j : ℕ) : frontier (domain D hr j) = {x | defining D hr j x = level j} :=
  sublevel_frontier (defining_smooth D hr hc hinner j).continuous
    (defining_convex D hr hc hinner j) (defining_zero_lt D hr hc hinner j)

theorem defining_gradient_nonzero (j : ℕ) {x : Space d} (hx : defining D hr j x = level j) :
    gradient (defining D hr j) x ≠ 0 :=
  level_gradient_nonzero (defining_convex D hr hc hinner j)
    ((defining_smooth D hr hc hinner j).differentiable (by simp)) (defining_zero_lt D hr hc hinner j) hx

theorem closed_sublevel_gauge (j : ℕ) {x : Space d} (hx : defining D hr j x ≤ level j) :
    gauge D x ≤ 1 - scale j := by
  have he := (abs_le.mp ((smoothedGauge_properties D hr hc hinner j).2.2 x)).1
  have hp := mul_nonneg (scale_pos j).le (sq_nonneg ‖x‖)
  dsimp only [defining, level] at hx
  linarith

theorem closure_subset (ho : IsOpen D) (j : ℕ) : closure (domain D hr j) ⊆ D := by
  intro x hx
  rw [domain_closure D hr hc hinner] at hx
  have hg : gauge D x < 1 := (closed_sublevel_gauge D hr hc hinner j hx).trans_lt (by linarith [scale_pos j])
  rw [← gauge_strict_sublevel ho hc hr hinner]
  exact hg

theorem closure_norm_bound {R : ℝ} (hR : 0 < R) (houter : D ⊆ closedBall 0 R) (j : ℕ)
    {x : Space d} (hx : x ∈ closure (domain D hr j)) : ‖x‖ ≤ R * (1 - scale j) := by
  rw [domain_closure D hr hc hinner] at hx
  have hu := (gauge_bounds hr hR hinner houter x).1.trans (closed_sublevel_gauge D hr hc hinner j hx)
  simpa only [mul_comm] using (div_le_iff₀ hR).mp hu

theorem closure_compact {R : ℝ} (hR : 0 < R) (houter : D ⊆ closedBall 0 R) (j : ℕ) :
    IsCompact (closure (domain D hr j)) := by
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_closure,
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : Space d) (R * (1 - scale j)))).subset ?_⟩
  intro x hx
  simpa only [mem_closedBall, dist_zero_right] using closure_norm_bound D hr hc hinner hR houter j hx

theorem eventually_contains_compact (ho : IsOpen D) {R : ℝ} (hR : 0 < R)
    (houter : D ⊆ closedBall 0 R) {S : Set (Space d)} (hS : IsCompact S) (hSD : S ⊆ D) :
    ∀ᶠ j in atTop, S ⊆ domain D hr j := by
  by_cases hn : S.Nonempty
  · obtain ⟨a, ha, hmax⟩ := hS.exists_isMaxOn hn (gauge_lipschitz hc hr hinner).continuous.continuousOn
    have hb : gauge D a < 1 := gauge_lt_one_of_mem_of_isOpen ho (hSD ha)
    have ht := scale_tendsto.mul_const (3 + R ^ 2)
    simp only [zero_mul] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hb))] with j hj
    intro x hx
    have he := (abs_le.mp ((smoothedGauge_properties D hr hc hinner j).2.2 x)).2
    have hpx : gauge D x ≤ gauge D a := hmax hx
    have hnx : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using houter (hSD hx)
    have hnxsq : ‖x‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hnx
    have hm := mul_nonneg (scale_pos j).le (sub_nonneg.mpr hnxsq)
    change smoothedGauge D hr j x + scale j * ‖x‖ ^ 2 < 1 - 2 * scale j
    nlinarith
  · simp only [Set.not_nonempty_iff_eq_empty] at hn
    simp [hn]

end HotSpots.ConvexExhaustion
