import HotSpots.Foundations.ConvexSmoothDensity

/-! Nonnegative full H1 functions admit ambient nonnegative smooth compact
approximations on a bounded open convex domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.Mollification
variable {d : ℕ} {D O : Set (Space d)}

theorem mollify_nonnegative (hO : MeasurableSet O) (ρ : ProbabilityKernel d)
    {f : Space d → ℝ} (hf : ∀ᵐ x ∂volume.restrict O, 0 ≤ f x) (x : Space d) :
    0 ≤ mollify O ρ f x := by
  rw [mollify_integral hO]
  apply integral_nonneg_of_ae
  filter_upwards [hf] with y hy
  exact mul_nonneg hy (ρ.nonneg _)

theorem exists_nonnegative_smooth_graph_approximation
    (hO : MeasurableSet O) (hOb : Bornology.IsBounded O)
    (hD : MeasurableSet D) {b : ℝ} (hb : 0 < b) (hbuffer : ∀ x ∈ D, closedBall x b ⊆ O)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient O f G)
    (hp : ∀ᵐ x ∂volume.restrict O, 0 ≤ f x) :
    ∃ (hfD : HasH1Gradient D f G) (u : ℕ → Space d → ℝ)
      (hu : ∀ n, HasH1Gradient D (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧ ∀ x, 0 ≤ u n x) ∧
      Tendsto (fun n => Sobolev.ofHasH1Gradient (hu n)) atTop
        (𝓝 (Sobolev.ofHasH1Gradient hfD)) := by
  let k : ℕ → ProbabilityKernel d := fun n => ProbabilityKernel.ofBump (bump d n)
  have hrad (n : ℕ) : tsupport (k n) ⊆ closedBall (0 : Space d) (bump d n).rOut := by
    rw [ProbabilityKernel.ofBump_tsupport]
  have hk (n : ℕ) : ContDiff ℝ ∞ (k n) := (bump d n).contDiff_normed
  have hkc (n : ℕ) : HasCompactSupport (k n) := (bump d n).hasCompactSupport_normed
  have hDO : D ⊆ O := fun x hx => hbuffer x hx (mem_closedBall_self hb.le)
  let u := fun n => mollify O (k n) f
  have hu n := mollify_admissible (D := D) hO hOb (hk n) (hkc n) hf.1
  refine ⟨hf.restrict hDO, u, fun n => (hu n).2.2,
    fun n => ⟨(hu n).1, (hu n).2.1, mollify_nonnegative hO (k n) hp⟩, ?_⟩
  exact Sobolev.ofHasH1Gradient_tendsto (fun n => (hu n).2.2) (hf.restrict hDO)
    (scalar_error_tendsto k _ (bump_rOut_tendsto d) hrad hO hD hDO hf.1)
    (gradient_error_tendsto k _ (bump_rOut_tendsto d) hrad hk hkc hO hD hb hbuffer hf)

end HotSpots.Mollification

namespace HotSpots.Sobolev
open ConvexDomain
variable {d : ℕ} {K : Set (Space d)}

def smoothNonnegativePairs (K : Set (Space d)) : Set (graph K) :=
  {z | ∃ (u : Space d → ℝ) (hu : HasH1Gradient K u (gradient u)),
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ x, 0 ≤ u x) ∧ z = ofHasH1Gradient hu}

theorem ofHasH1Gradient_mem_closure_smoothNonnegativePairs
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    (hp : ∀ᵐ x ∂volume.restrict K, 0 ≤ f x) :
    ofHasH1Gradient hf ∈ closure (smoothNonnegativePairs K) := by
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
  have hbuf : ∀ x ∈ K, closedBall x (bufferRadius r t) ⊆ O := by
    intro x hx y hy
    have hm : y - x ∈ closedBall (0 : Space d) (bufferRadius r t) := by
      simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hy
    have hh := closure_add_closedBall_subset ho hc hr hball ht ht1 x (subset_closure hx) (y - x) hm
    simpa only [add_sub_cancel] using hh
  have hpullpos : ∀ᵐ x ∂volume.restrict O, 0 ≤ (f ∘ homothety a t) x :=
    (homothety_quasiMeasurePreserving a ht.ne' K).ae hp
  obtain ⟨hfK, u, hu, hs, hconv⟩ := Mollification.exists_nonnegative_smooth_graph_approximation
    hO.measurableSet hOb ho.measurableSet (bufferRadius_pos hr ht ht1) hbuf
    (hf.affine_pullback a ht.ne') hpullpos
  apply mem_closure_of_tendsto hconv
  exact Eventually.of_forall fun j => ⟨u j, hu j, (hs j).1, (hs j).2.1, (hs j).2.2, rfl⟩

theorem exists_nonnegative_smooth_graph_approximation
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    (hp : ∀ᵐ x ∂volume.restrict K, 0 ≤ f x) :
    ∃ (u : ℕ → Space d → ℝ) (hu : ∀ n, HasH1Gradient K (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧ ∀ x, 0 ≤ u n x) ∧
      Tendsto (fun n => ofHasH1Gradient (hu n)) atTop (𝓝 (ofHasH1Gradient hf)) := by
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp
    (ofHasH1Gradient_mem_closure_smoothNonnegativePairs ho hb hc hn hf hp)
  choose u hu hs hcompact hp heq using hz
  refine ⟨u, hu, fun n => ⟨hs n, hcompact n, hp n⟩, ?_⟩
  exact ht.congr' (Eventually.of_forall heq)

end HotSpots.Sobolev

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {K : Set (Space d)}

theorem exists_nonnegative_smooth_graph_approximation (W : Weight K)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    (hp : ∀ᵐ x ∂volume.restrict K, 0 ≤ f x) :
    ∃ (u : ℕ → Space d → ℝ) (hu : ∀ n, HasH1Gradient K (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧ ∀ x, 0 ≤ u n x) ∧
      Tendsto (fun n => ofHasH1Gradient W (hu n)) atTop (𝓝 (ofHasH1Gradient W hf)) := by
  obtain ⟨u, hu, hs, ht⟩ := Sobolev.exists_nonnegative_smooth_graph_approximation ho hb hc hn hf hp
  refine ⟨u, hu, hs, ?_⟩
  simpa only [Function.comp_def, graphEquiv_ofHasH1Gradient W ho] using
    ((graphEquiv W).continuous.tendsto (Sobolev.ofHasH1Gradient hf)).comp ht

end HotSpots.WeightedSobolev
