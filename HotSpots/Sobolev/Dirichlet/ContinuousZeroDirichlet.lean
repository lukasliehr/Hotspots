import HotSpots.Sobolev.Dirichlet.DirichletSpace
import HotSpots.Sobolev.Cylinder.ShiftedGraphTruncation
import HotSpots.Spectrum.Forms.ConstantMode

/-! A continuous zero boundary representative belongs to the actual
compact-test closure. Graph continuity of truncation supplies the limit. -/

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
variable [IsFiniteMeasure (volume.restrict D)]

theorem shiftedPositivePart_eq (δ : ℝ) (u : graph W) :
    shiftedPositivePart W ho hb hc hn δ u = positivePart W ho hb hc hn (u - δ • constantOne W) := by
  apply scalarMap_injective W ho
  apply Lp.ext
  have hp := positivePart_scalar W ho hb hc hn (u - δ • constantOne W)
  rw [map_sub, map_smul] at hp
  filter_upwards [shiftedPositivePart_scalar W ho hb hc hn δ u, hp,
    Lp.coeFn_sub (scalarMap W u) (δ • scalarMap W (constantOne W)),
    Lp.coeFn_smul δ (scalarMap W (constantOne W)),
    scalar_ofHasH1Gradient W (hasH1Gradient_const D 1)] with x hs hp hd hm hc
  rw [hs, hp, hd]
  change max (scalarMap W u x - δ) 0 = max (scalarMap W u x - (δ • scalarMap W (constantOne W)) x) 0
  rw [hm]
  change max (scalarMap W u x - δ) 0 = max (scalarMap W u x - δ * scalarMap W (constantOne W) x) 0
  rw [show scalarMap W (constantOne W) x = 1 from hc, mul_one]

theorem shiftedPositivePart_continuous_shift (u : graph W) :
    Continuous (fun δ : ℝ => shiftedPositivePart W ho hb hc hn δ u) := by
  simp_rw [shiftedPositivePart_eq W ho hb hc hn]
  exact (positivePart_continuous W ho hb hc hn).comp
    (continuous_const.sub (continuous_id.smul continuous_const))

def trim (δ : ℝ) (u : graph W) : graph W :=
  shiftedPositivePart W ho hb hc hn δ u - shiftedPositivePart W ho hb hc hn δ (-u)

theorem trim_scalar (δ : ℝ) (u : graph W) :
    scalarMap W (trim W ho hb hc hn δ u) =ᵐ[W.measure]
      fun x => max (scalarMap W u x - δ) 0 - max (-scalarMap W u x - δ) 0 := by
  unfold trim
  rw [map_sub]
  have hm := shiftedPositivePart_scalar W ho hb hc hn δ (-u)
  rw [map_neg] at hm
  filter_upwards [shiftedPositivePart_scalar W ho hb hc hn δ u, hm,
    Lp.coeFn_neg (scalarMap W u),
    Lp.coeFn_sub (scalarMap W (shiftedPositivePart W ho hb hc hn δ u))
      (scalarMap W (shiftedPositivePart W ho hb hc hn δ (-u)))] with x hp hm hneg hs
  rw [hs]
  change scalarMap W (shiftedPositivePart W ho hb hc hn δ u) x -
    scalarMap W (shiftedPositivePart W ho hb hc hn δ (-u)) x = _
  rw [hp, hm, hneg]
  rfl

theorem trim_zero (u : graph W) : trim W ho hb hc hn 0 u = u := by
  apply scalarMap_injective W ho
  apply Lp.ext
  filter_upwards [trim_scalar W ho hb hc hn 0 u] with x hx
  rw [hx, sub_zero, sub_zero]
  by_cases h : 0 ≤ scalarMap W u x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · have h' := le_of_not_ge h
    rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
    ring

theorem trim_tendsto_zero (u : graph W) :
    Tendsto (fun δ : ℝ => trim W ho hb hc hn δ u) (𝓝[>] 0) (𝓝 u) := by
  have hcont : Continuous (fun δ : ℝ => trim W ho hb hc hn δ u) :=
    (shiftedPositivePart_continuous_shift W ho hb hc hn u).sub
      (shiftedPositivePart_continuous_shift W ho hb hc hn (-u))
  simpa only [trim_zero W ho hb hc hn] using
    hcont.continuousAt.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

include ho hb hc hn

theorem continuous_zero_boundary_mem {u : graph W} {f : Space d → ℝ}
    (hf : ContinuousOn f (closure D))
    (hrep : scalarMap W u =ᵐ[W.measure] f)
    (hzero : ∀ x ∈ frontier D, f x = 0) : u ∈ space W := by
  apply (space_isClosed W).mem_of_tendsto (trim_tendsto_zero W ho hb hc hn u)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  let F : Set (Space d) := {x | x ∈ closure D ∧ δ ≤ |f x|}
  have hF : IsCompact F := by
    letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hb.isCompact_closure
    have hclosed : IsClosed {x : closure D | δ ≤ |f x|} :=
      isClosed_le continuous_const hf.restrict.abs
    have hh := hclosed.isCompact.image continuous_subtype_val
    convert hh using 1
    ext x
    constructor
    · rintro ⟨hx, hδx⟩
      exact ⟨⟨x, hx⟩, hδx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
  have hFD : F ⊆ D := by
    intro x hx
    by_contra hnot
    have hfront : x ∈ frontier D := by
      rw [frontier, ho.interior_eq]
      exact ⟨hx.1, hnot⟩
    have hlow := hx.2
    rw [hzero x hfront, abs_zero] at hlow
    exact (not_le_of_gt hδ) hlow
  apply mem_space_of_compact_support W ho hb hF hFD
  filter_upwards [trim_scalar W ho hb hc hn δ u, hrep,
    W.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x ht hx hxD hnot
  have hsmall : |f x| < δ := lt_of_not_ge (fun h => hnot ⟨subset_closure hxD, h⟩)
  have hbounds := abs_lt.mp hsmall
  rw [ht, hx, max_eq_right (by linarith : f x - δ ≤ 0),
    max_eq_right (by linarith : -f x - δ ≤ 0), sub_self]

omit [IsFiniteMeasure (volume.restrict D)] in
theorem continuous_zero_boundary_mem_of_bounded {u : graph W} {f : Space d → ℝ}
    (hf : ContinuousOn f (closure D)) (hrep : scalarMap W u =ᵐ[W.measure] f)
    (hzero : ∀ x ∈ frontier D, f x = 0) : u ∈ space W := by
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  exact continuous_zero_boundary_mem W ho hb hc hn hf hrep hzero

end HotSpots.Dirichlet
