import HotSpots.Heat.Approximation.ConvexSublevelBoundary
import HotSpots.Sobolev.Compactness.ConvexLocalVolume

/-! The exact closed sublevel and frontier, with an arbitrary interior point. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.ConvexExhaustion
variable {d : ℕ} {q : Space d → ℝ} {c : ℝ} {a : Space d}

theorem sublevel_closure_of_point (hq : Continuous q) (hc : ConvexOn ℝ univ q) (ha : q a < c) :
    closure {x | q x < c} = {x | q x ≤ c} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : q x < c) => (show q x ≤ c from hx.le))
      (isClosed_le hq continuous_const)
  · intro x hx
    have ht : Tendsto (fun t : ℝ => (1 - t) • x + t • a) (𝓝[>] 0) (𝓝 x) := by
      have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        (continuous_id.tendsto (0 : ℝ)).mono_left inf_le_left
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hi).smul
        (tendsto_const_nhds (x := x))).add (hi.smul (tendsto_const_nhds (x := a)))
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with t ht0 ht1
    have htpos : 0 < t := ht0
    have hqbound := hc.2 (mem_univ x) (mem_univ a)
      (sub_nonneg.mpr ht1.le) htpos.le (by ring : 1 - t + t = 1)
    simp only [smul_eq_mul] at hqbound
    change q ((1 - t) • x + t • a) < c
    have hmul := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht1.le)
    nlinarith [mul_pos htpos (sub_pos.mpr ha)]

theorem sublevel_frontier_of_point (hq : Continuous q) (hc : ConvexOn ℝ univ q) (ha : q a < c) :
    frontier {x | q x < c} = {x | q x = c} := by
  rw [frontier, sublevel_closure_of_point hq hc ha, (isOpen_lt hq continuous_const).interior_eq]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end HotSpots.ConvexExhaustion
