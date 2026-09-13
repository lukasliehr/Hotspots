import HotSpots.Foundations.DirichletSpace

/-! The actual compact-test closure is an order ideal in the full weak
graph. The approximants are clipped by compactly supported graph functions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}
variable (W : Weight D) (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hc : Convex ℝ D) (hn : D.Nonempty)

def belowApprox (u v : graph W) : graph W :=
  v - positivePart W ho hb hc hn (v - absolute W ho hb hc hn u)

theorem belowApprox_scalar (u v : graph W) :
    scalarMap W (belowApprox W ho hb hc hn u v) =ᵐ[W.measure]
      fun x => min (scalarMap W v x) |scalarMap W u x| := by
  have hp := positivePart_scalar W ho hb hc hn (v - absolute W ho hb hc hn u)
  rw [map_sub] at hp
  unfold belowApprox
  rw [map_sub]
  filter_upwards [hp, absolute_scalar W ho hb hc hn u,
    Lp.coeFn_sub (scalarMap W v) (scalarMap W (absolute W ho hb hc hn u)),
    Lp.coeFn_sub (scalarMap W v)
      (scalarMap W (positivePart W ho hb hc hn (v - absolute W ho hb hc hn u)))] with x hp ha hd hs
  rw [hs]
  change scalarMap W v x - scalarMap W (positivePart W ho hb hc hn (v - absolute W ho hb hc hn u)) x = _
  rw [hp, hd]
  change scalarMap W v x - max (scalarMap W v x - scalarMap W (absolute W ho hb hc hn u) x) 0 = _
  rw [ha]
  by_cases h : scalarMap W v x ≤ |scalarMap W u x|
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  · have h' := le_of_not_ge h
    rw [max_eq_left (sub_nonneg.mpr h'), min_eq_right h']
    ring

theorem belowApprox_continuous (v : graph W) : Continuous (fun u => belowApprox W ho hb hc hn u v) :=
  continuous_const.sub ((positivePart_continuous W ho hb hc hn).comp
    (continuous_const.sub (absolute_continuous W ho hb hc hn)))

theorem belowApprox_mem_compactPairs {u v : graph W} (hu : u ∈ compactPairs W)
    (hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x) :
    belowApprox W ho hb hc hn u v ∈ compactPairs W := by
  obtain ⟨F, hF, hFD, hz⟩ := hu
  refine ⟨F, hF, hFD, ?_⟩
  filter_upwards [hz, hv, belowApprox_scalar W ho hb hc hn u v] with x hx hv he hnot
  rw [he, hx hnot, abs_zero, min_eq_right hv]

theorem belowApprox_eq_self {u v : graph W}
    (hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x ∧ scalarMap W v x ≤ scalarMap W u x) :
    belowApprox W ho hb hc hn u v = v := by
  apply scalarMap_injective W ho
  apply Lp.ext
  filter_upwards [belowApprox_scalar W ho hb hc hn u v, hv] with x he hv
  rw [he, abs_of_nonneg (hv.1.trans hv.2), min_eq_left hv.2]

include ho hb hc hn

/-- Order ideal property in the actual graph, with no boundary trace premise. -/
theorem order_ideal {u v : graph W} (hu : u ∈ space W)
    (hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x ∧ scalarMap W v x ≤ scalarMap W u x) :
    v ∈ space W := by
  have hucl : u ∈ closure (compactPairs W : Set (graph W)) := by
    rw [space_eq_compactPairs_closure W ho hb] at hu
    exact hu
  obtain ⟨uSeq, hSeq, ht⟩ := mem_closure_iff_seq_limit.mp hucl
  have hlim := (belowApprox_continuous W ho hb hc hn v).continuousAt.tendsto.comp ht
  rw [belowApprox_eq_self W ho hb hc hn hv] at hlim
  apply (space_isClosed W).mem_of_tendsto hlim
  exact Eventually.of_forall fun j => compactPairs_le_space W ho hb
    (belowApprox_mem_compactPairs W ho hb hc hn (hSeq j) (hv.mono fun _ h => h.1))

/-- Subtracting a nonnegative graph function preserves the zero-boundary
positive-part condition. -/
theorem positive_sub_mem_space {f z : graph W}
    (hf : positivePart W ho hb hc hn f ∈ space W)
    (hz : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W z x) :
    positivePart W ho hb hc hn (f - z) ∈ space W := by
  apply order_ideal W ho hb hc hn hf
  have he : scalarMap W (f - z) = scalarMap W f - scalarMap W z := map_sub _ _ _
  filter_upwards [positivePart_scalar W ho hb hc hn (f - z),
    positivePart_scalar W ho hb hc hn f, hz,
    Lp.coeFn_sub (scalarMap W f) (scalarMap W z)] with x hsub hf hx heq
  rw [hsub, hf, he, heq]
  exact ⟨le_max_right _ _, max_le_max (sub_le_self _ hx) le_rfl⟩

end HotSpots.Dirichlet
