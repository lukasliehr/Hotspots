import HotSpots.Sobolev.Approximation.MollificationGradientBound
import HotSpots.Sobolev.Approximation.MollificationCutoff

/-! Strong smooth approximation with a fixed gradient bound on the whole closure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.Sobolev

open ConvexDomain Mollification
variable {d : ℕ} {K : Set (Space d)}

def boundedSmoothPairs (K : Set (Space d)) (L : ℝ) : Set (graph K) :=
  {z | ∃ (u : Space d → ℝ) (hu : HasH1Gradient K u (gradient u)),
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      (∀ x ∈ closure K, ‖gradient u x‖ ≤ L) ∧ z = ofHasH1Gradient hu}

theorem ofHasH1Gradient_mem_closure_boundedSmoothPairs
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    {L : ℝ} (hL : 0 ≤ L) (hG : ∀ᵐ x ∂volume.restrict K, ‖G x‖ ≤ L) :
    ofHasH1Gradient hf ∈ closure (boundedSmoothPairs K L) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  obtain ⟨a, ha⟩ := hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho a ha
  obtain ⟨hpull, hlim⟩ := convex_pullback_sequence_tendsto hc ha hf
    (fun n => ⟨(contractionParameter_bounds n).1, (contractionParameter_bounds n).2.le⟩)
    contractionParameter_tendsto
  apply isClosed_closure.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  let t := contractionParameter n
  have ht : 0 < t := (contractionParameter_bounds n).1
  have ht1 : t < 1 := (contractionParameter_bounds n).2
  let O := homothety a t ⁻¹' K
  have hO : IsOpen O := homothety_preimage_isOpen a t ho
  have hOb : Bornology.IsBounded O := homothety_preimage_isBounded a ht.ne' hb
  have hb0 : 0 < bufferRadius r t := bufferRadius_pos hr ht ht1
  have hbuf : ∀ x ∈ closure K, closedBall x (bufferRadius r t) ⊆ O := by
    intro x hx y hy
    have hm : y - x ∈ closedBall (0 : Space d) (bufferRadius r t) := by
      simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hy
    have hh := closure_add_closedBall_subset ho hc hr hball ht ht1 x hx (y - x) hm
    simpa only [add_sub_cancel] using hh
  let hfO := hf.affine_pullback a ht.ne'
  obtain ⟨χ, hχ, hcχ, hsχ, hrange, δ, hδ, hone⟩ := exists_compact_cutoff
    hb.isCompact_closure hO hOb (fun x hx => hbuf x hx (mem_closedBall_self hb0.le))
  have hχf : MemLp (fun x => χ x * f (homothety a t x)) 2 (volume.restrict O) := by
    apply hfO.1.of_le (hχ.continuous.aestronglyMeasurable.mul hfO.1.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖χ x * f (homothety a t x)‖ ≤ ‖f (homothety a t x)‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hrange x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hrange x).2
  let k : ℕ → ProbabilityKernel d := fun j => ProbabilityKernel.ofBump (bump d j)
  let v : ℕ → Space d → ℝ := fun j => mollify O (k j) (f ∘ homothety a t)
  let u : ℕ → Space d → ℝ := fun j => mollify O (k j) (fun x => χ x * f (homothety a t x))
  have hloc : ∀ᶠ j in atTop, ∀ x ∈ closure K, u j =ᶠ[𝓝 x] v j :=
    eventually_mollify_cutoff_eq_nhds hO.measurableSet hδ hone
  have hadm (j : ℕ) : ContDiff ℝ ∞ (u j) ∧ HasCompactSupport (u j) ∧
      HasH1Gradient K (u j) (gradient (u j)) :=
    mollify_admissible hO.measurableSet hOb (bump d j).contDiff_normed
      (bump d j).hasCompactSupport_normed hχf
  have hrad (j : ℕ) : tsupport (k j) ⊆ closedBall (0 : Space d) (bump d j).rOut := by
    rw [ProbabilityKernel.ofBump_tsupport]
  have hDO : K ⊆ O := fun x hx => hbuf x (subset_closure hx) (mem_closedBall_self hb0.le)
  have hs := scalar_error_tendsto k _ (bump_rOut_tendsto d) hrad hO.measurableSet
    ho.measurableSet hDO hfO.1
  have hg := gradient_error_tendsto k _ (bump_rOut_tendsto d) hrad
    (fun j => (bump d j).contDiff_normed) (fun j => (bump d j).hasCompactSupport_normed)
    hO.measurableSet ho.measurableSet hb0 (fun x hx => hbuf x (subset_closure hx)) hfO
  have hs' : Tendsto (fun j => ∫ x in K, ‖u j x - f (homothety a t x)‖ ^ 2) atTop (𝓝 0) := by
    apply hs.congr'
    filter_upwards [hloc] with j hj
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [(hj x (subset_closure hx)).eq_of_nhds]
    rfl
  have hg' : Tendsto (fun j => ∫ x in K, ‖gradient (u j) x - t • G (homothety a t x)‖ ^ 2)
      atTop (𝓝 0) := by
    apply hg.congr'
    filter_upwards [hloc] with j hj
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [(hj x (subset_closure hx)).gradient_eq]
  have hconv := ofHasH1Gradient_tendsto (fun j => (hadm j).2.2) (hpull n) hs' hg'
  apply mem_closure_of_tendsto hconv
  have hbound := eventually_mollify_gradient_bound hO.measurableSet hb0 hbuf hfO
    (mul_nonneg ht.le hL) (affine_gradient_bound a ht hG)
  filter_upwards [hbound, hloc] with j hj hjloc
  refine ⟨u j, (hadm j).2.2, (hadm j).1, (hadm j).2.1, ?_, rfl⟩
  intro x hx
  rw [(hjloc x hx).gradient_eq]
  exact (hj x hx).trans (mul_le_of_le_one_left hL ht1.le)

theorem exists_bounded_smooth_graph_approximation
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    {L : ℝ} (hL : 0 ≤ L) (hG : ∀ᵐ x ∂volume.restrict K, ‖G x‖ ≤ L) :
    ∃ (u : ℕ → Space d → ℝ) (hu : ∀ n, HasH1Gradient K (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧
        ∀ x ∈ closure K, ‖gradient (u n) x‖ ≤ L) ∧
      Tendsto (fun n => ofHasH1Gradient (hu n)) atTop (𝓝 (ofHasH1Gradient hf)) := by
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp
    (ofHasH1Gradient_mem_closure_boundedSmoothPairs ho hb hc hn hf hL hG)
  choose u hu hs hcompact hbound heq using hz
  exact ⟨u, hu, fun n => ⟨hs n, hcompact n, hbound n⟩,
    ht.congr' (Eventually.of_forall heq)⟩

theorem lipschitzOn_of_gradient_bound {S : Set (Space d)} (hc : Convex ℝ S)
    {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) {L : ℝ≥0}
    (hL : ∀ x ∈ S, ‖gradient u x‖ ≤ (L : ℝ)) : LipschitzOnWith L u S := by
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hu.differentiable (by simp) x) _ hc
  intro x hx
  have he : ‖gradient u x‖ = ‖fderiv ℝ u x‖ := (InnerProductSpace.toDual ℝ (Space d)).symm.norm_map _
  exact_mod_cast he ▸ hL x hx

end HotSpots.Sobolev
