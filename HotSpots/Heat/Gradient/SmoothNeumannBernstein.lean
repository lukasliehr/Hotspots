import HotSpots.Heat.Gradient.BernsteinStrip

/-! Bernstein's exact M/sqrt(2t) gradient estimate for a supplied smooth
positive-time Neumann solution. No data or compatibility at time zero. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ} {q U : Space d → ℝ} {c M : ℝ} {F : ℝ × Space d → ℝ}
  {O : Set (Space d)}

theorem smooth_neumann_bernstein (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c}) (hn : ({x | q x < c} : Set (Space d)).Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hU : ContDiffOn ℝ ∞ U O) (hUc : ConvexOn ℝ O U)
    (hDO : {x | q x ≤ c} ⊆ O) (hF : PositiveSmoothNeumann q c U F M)
    {t : ℝ} (ht : 0 < t) {x : Space d} (hx : q x ≤ c) :
    ‖gradient (spatialSlice F t) x‖ ≤ M / Real.sqrt (2 * t) := by
  have hevent : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (t - s) * ‖gradient (spatialSlice F t) x‖ ^ 2 ≤ M ^ 2 / 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht)] with s hs hst
    exact bernstein_strip_bound hq hc hb hn hg hO hU hUc hDO hF hs hst.le hx
  have hlimit : Tendsto (fun s : ℝ => (t - s) * ‖gradient (spatialSlice F t) x‖ ^ 2)
      (𝓝[>] 0) (𝓝 (t * ‖gradient (spatialSlice F t) x‖ ^ 2)) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [sub_zero] using ((tendsto_const_nhds (x := t)).sub hi).mul_const
      (‖gradient (spatialSlice F t) x‖ ^ 2)
  have henergy := le_of_tendsto hlimit hevent
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF.bound t ht x hx)
  have hroot : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by linarith)
  apply (le_div_iff₀ hroot).mpr
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hroot.le) hM).mp
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * t)]
  nlinarith

theorem smooth_neumann_bernstein_on_closure (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c}) (hn : ({x | q x < c} : Set (Space d)).Nonempty)
    (hg : ∀ x ∈ frontier {x | q x < c}, gradient q x ≠ 0)
    (hO : IsOpen O) (hU : ContDiffOn ℝ ∞ U O) (hUc : ConvexOn ℝ O U)
    (hDO : closure {x | q x < c} ⊆ O) (hF : PositiveSmoothNeumann q c U F M)
    {t : ℝ} (ht : 0 < t) :
    ∀ x ∈ closure {x | q x < c}, ‖gradient (spatialSlice F t) x‖ ≤ M / Real.sqrt (2 * t) := by
  obtain ⟨a, ha⟩ := hn
  have hcl := ConvexExhaustion.sublevel_closure_of_point hq.continuous hc ha
  have hfr := ConvexExhaustion.sublevel_frontier_of_point hq.continuous hc ha
  rw [hcl] at hDO ⊢
  rw [hfr] at hg
  intro x hx
  exact smooth_neumann_bernstein hq hc hb ⟨a, ha⟩ hg hO hU hUc hDO hF ht hx

end HotSpots.ClassicalPDE
