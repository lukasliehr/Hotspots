import HotSpots.Heat.Gradient.ConvexNormalGeometry
import HotSpots.Heat.Gradient.SpatialExtremum

/-! Direct compact-cylinder comparison for a strict interior residual and
strict outward derivative. Endpoint time derivatives are one-sided. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

structure CylinderRegularity (H Ht : ℝ → Space d → ℝ) (s T : ℝ) (K : Set (Space d)) : Prop where
  continuous : ContinuousOn (Function.uncurry H) (Icc s T ×ˢ K)
  space : ∀ t ∈ Icc s T, ∀ x ∈ K, ContDiffAt ℝ 2 (H t) x
  time : ∀ t ∈ Icc s T, ∀ x ∈ K, HasDerivWithinAt (fun τ => H τ x) (Ht t x) (Icc s T) t

theorem terminal_max_time_nonneg {H Ht : ℝ → Space d → ℝ} {s T t : ℝ}
    {K : Set (Space d)} (hH : CylinderRegularity H Ht s T K)
    (ht : t ∈ Ioc s T) {x : Space d} (hx : x ∈ K)
    (hm : ∀ τ ∈ Icc s T, H τ x ≤ H t x) : 0 ≤ Ht t x := by
  have hi : Icc s T ∈ 𝓝[<] t := by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds ht.1), self_mem_nhdsWithin] with τ hτ hτt
    exact ⟨hτ.le, hτt.le.trans ht.2⟩
  apply ScalarExtremum.left_max_derivative_nonneg
    ((hH.time t ⟨ht.1.le, ht.2⟩ x hx).mono_of_mem_nhdsWithin hi)
  filter_upwards [hi] with τ hτ
  exact hm τ hτ

theorem strict_parabolic_comparison {q : Space d → ℝ} {c s T B : ℝ}
    {H Ht : ℝ → Space d → ℝ} {b : Space d → Space d}
    (hq : ContDiff ℝ ∞ q) (hK : IsCompact {x | q x ≤ c})
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hH : CylinderRegularity H Ht s T {x | q x ≤ c})
    (hpde : ∀ t ∈ Ioc s T, ∀ x, q x < c →
      Ht t x - (Δ (H t)) x + inner ℝ (b x) (gradient (H t) x) < 0)
    (hboundary : ∀ t ∈ Ioc s T, ∀ x, q x = c →
      inner ℝ (gradient (H t) x) (NormalCoordinates.unitNormal (gradient q x)) < 0)
    (hstart : ∀ x, q x ≤ c → H s x ≤ B) :
    ∀ t ∈ Icc s T, ∀ x, q x ≤ c → H t x ≤ B := by
  intro t ht x hx
  by_contra! hfail
  obtain ⟨p, hp, hm⟩ := (isCompact_Icc.prod hK).exists_isMaxOn ⟨(t, x), ht, hx⟩ hH.continuous
  have hlarge : B < H p.1 p.2 := hfail.trans_le (hm (show (t, x) ∈ Icc s T ×ˢ {x | q x ≤ c} from ⟨ht, hx⟩))
  have hpt : p.1 ∈ Ioc s T := by
    refine ⟨lt_of_le_of_ne hp.1.1 ?_, hp.1.2⟩
    intro he
    have h0 := hstart p.2 hp.2
    rw [he] at h0
    exact (not_le_of_gt hlarge) h0
  have hspace : ∀ y, q y ≤ c → H p.1 y ≤ H p.1 p.2 :=
    fun y hy => hm (show (p.1, y) ∈ Icc s T ×ˢ {x | q x ≤ c} from ⟨hp.1, hy⟩)
  by_cases hlevel : q p.2 = c
  · have hnormal := ConvexExhaustion.boundary_max_normal_nonneg
      ((hq.differentiable (by simp)) p.2) hlevel (hg p.2 hlevel)
      ((hH.space p.1 hp.1 p.2 hp.2).differentiableAt (by norm_num))
      (fun y hy => hspace y hy.le)
    exact (not_lt_of_ge hnormal) (hboundary p.1 hpt p.2 hlevel)
  · have hin : q p.2 < c := lt_of_le_of_ne hp.2 hlevel
    have hlocal : IsLocalMax (H p.1) p.2 := by
      filter_upwards [hq.continuous.continuousAt.eventually (gt_mem_nhds hin)] with y hy
      exact hspace y hy.le
    have htime := terminal_max_time_nonneg hH hpt hp.2 (fun τ hτ =>
      hm (show (τ, p.2) ∈ Icc s T ×ˢ {x | q x ≤ c} from ⟨hτ, hp.2⟩))
    have hlap := maximum_laplacian_nonpos hlocal (hH.space p.1 hp.1 p.2 hp.2)
    have hres := hpde p.1 hpt p.2 hin
    rw [maximum_gradient_zero hlocal, inner_zero_right] at hres
    linarith

end HotSpots.ClassicalPDE
