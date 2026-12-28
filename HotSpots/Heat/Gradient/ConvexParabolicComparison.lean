import HotSpots.Heat.Gradient.ParabolicStrictification
import HotSpots.Heat.Gradient.ConvexSublevelGeometry

/-! The convex Neumann parabolic comparison principle, proved by the explicit
quadratic strict barrier, compact maxima, and epsilon tending to zero. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

theorem comparison_with_inner_ball {q : Space d → ℝ} {c s T B K r R : ℝ} {a : Space d}
    {H Ht : ℝ → Space d → ℝ} {b : Space d → Space d}
    (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q) (hcompact : IsCompact {x | q x ≤ c})
    (hg : ∀ x, q x = c → gradient q x ≠ 0) (hr : 0 < r)
    (hinner : Metric.ball a r ⊆ {x | q x < c})
    (houter : ∀ x, q x ≤ c → ‖x - a‖ ≤ R)
    (hb : ∀ x, q x ≤ c → ‖b x‖ ≤ K)
    (hH : CylinderRegularity H Ht s T {x | q x ≤ c})
    (hpde : ∀ t ∈ Ioc s T, ∀ x, q x < c →
      Ht t x - (Δ (H t)) x + inner ℝ (b x) (gradient (H t) x) ≤ 0)
    (hboundary : ∀ t ∈ Icc s T, ∀ x, q x = c →
      inner ℝ (gradient (H t) x) (NormalCoordinates.unitNormal (gradient q x)) ≤ 0)
    (hstart : ∀ x, q x ≤ c → H s x ≤ B) :
    ∀ t ∈ Icc s T, ∀ x, q x ≤ c → H t x ≤ B := by
  let C : ℝ := 2 * d + 2 * K * R + 1
  have heps : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc s T, ∀ x, q x ≤ c → strictify H a s C ε t x ≤ B := by
    intro ε hε
    apply strict_parabolic_comparison hq hcompact hg (strictify_regular hH a C ε)
    · intro t ht x hx
      exact (strictify_residual hε (hH.space t ⟨ht.1.le, ht.2⟩ x hx.le)
        (hb x hx.le) (houter x hx.le) (hpde t ht x hx)).trans_lt (neg_neg_of_pos hε)
    · intro t ht x hx
      exact strictify_normal hε hr
        ((hH.space t ⟨ht.1.le, ht.2⟩ x hx.le).differentiableAt (by norm_num))
        (ConvexExhaustion.normal_inner_ball hc (hq.differentiable (by simp)) hx (hg x hx) hr hinner)
        (hboundary t ⟨ht.1.le, ht.2⟩ x hx)
    · intro x hx
      have h0 := hstart x hx
      change H s x - ε * (radiusSquare a x + C * (s - s)) ≤ B
      simp only [sub_self, mul_zero, add_zero]
      exact (sub_le_self _ (mul_nonneg hε.le (sq_nonneg _))).trans h0
  intro t ht x hx
  have hlimit : Tendsto (fun ε : ℝ => strictify H a s C ε t x) (𝓝[>] 0) (𝓝 (H t x)) := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [strictify, zero_mul, sub_zero] using
      (tendsto_const_nhds (x := H t x)).sub (he.mul_const (barrier a s C t x))
  apply le_of_tendsto hlimit
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact heps ε hε t ht x hx

/-- Comparison on the entire closed cylinder of a bounded nonempty smooth
convex regular sublevel. No compatibility condition at the initial time is used. -/
theorem convex_parabolic_comparison {q : Space d → ℝ} {c s T B K : ℝ}
    {H Ht : ℝ → Space d → ℝ} {b : Space d → Space d}
    (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hbounded : Bornology.IsBounded {x | q x < c}) (hn : ({x | q x < c} : Set (Space d)).Nonempty)
    (hg : ∀ x ∈ frontier {x | q x < c}, gradient q x ≠ 0)
    (hb : ∀ x ∈ closure {x | q x < c}, ‖b x‖ ≤ K)
    (hH : CylinderRegularity H Ht s T (closure {x | q x < c}))
    (hpde : ∀ t ∈ Ioc s T, ∀ x, q x < c →
      Ht t x - (Δ (H t)) x + inner ℝ (b x) (gradient (H t) x) ≤ 0)
    (hboundary : ∀ t ∈ Icc s T, ∀ x ∈ frontier {x | q x < c},
      inner ℝ (gradient (H t) x) (NormalCoordinates.unitNormal (gradient q x)) ≤ 0)
    (hstart : ∀ x ∈ closure {x | q x < c}, H s x ≤ B) :
    ∀ t ∈ Icc s T, ∀ x ∈ closure {x | q x < c}, H t x ≤ B := by
  have hopen : IsOpen {x | q x < c} := isOpen_lt hq.continuous continuous_const
  obtain ⟨a, ha, r, R, hr, _, hi, ho⟩ := ConvexDomain.exists_inner_outer_balls hopen hbounded hn
  have hcl := ConvexExhaustion.sublevel_closure_of_point hq.continuous hc ha
  have hfr := ConvexExhaustion.sublevel_frontier_of_point hq.continuous hc ha
  have hcompact : IsCompact {x | q x ≤ c} := hcl ▸ hbounded.isCompact_closure
  rw [hcl] at hb hH hstart ⊢
  rw [hfr] at hg hboundary
  apply comparison_with_inner_ball (R := R) hq hc hcompact hg hr hi ?_ hb hH hpde hboundary hstart
  intro x hx
  have hxmem : x ∈ closure {x | q x < c} := by rw [hcl]; exact hx
  have hx' := ho hxmem
  simpa only [Metric.mem_closedBall, dist_eq_norm] using hx'

end HotSpots.ClassicalPDE
