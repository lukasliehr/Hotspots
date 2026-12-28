import HotSpots.Sobolev.Approximation.AffineSobolevConvergence
import HotSpots.Sobolev.Approximation.DomainMollification
import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-! Ambient smooth compact functions are dense in the full convex Neumann form domain. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.ConvexDomain

def contractionParameter (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n / 2

theorem contractionParameter_bounds (n : ℕ) :
    0 < contractionParameter n ∧ contractionParameter n < 1 := by
  have hp : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) _
  have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [contractionParameter]
  constructor <;> linarith

theorem contractionParameter_tendsto : Tendsto contractionParameter atTop (𝓝 1) := by
  have hp : Tendsto (fun n => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh := (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub
    (hp.div_const 2)
  change Tendsto (fun n => 1 - (1 / 2 : ℝ) ^ n / 2) atTop (𝓝 1)
  simpa only [zero_div, sub_zero] using hh

end ConvexDomain

namespace Sobolev

open ConvexDomain
variable {d : ℕ} {K : Set (Space d)}

def smoothPairs (K : Set (Space d)) : Set (graph K) :=
  {z | ∃ (u : Space d → ℝ) (hu : HasH1Gradient K u (gradient u)),
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ z = ofHasH1Gradient hu}

theorem ofHasH1Gradient_mem_closure_smoothPairs (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G) :
    ofHasH1Gradient hf ∈ closure (smoothPairs K) := by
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
  obtain ⟨hfK, u, hu, hs, hconv⟩ := Mollification.exists_smooth_graph_approximation
    hO.measurableSet hOb ho.measurableSet (bufferRadius_pos hr ht ht1) hbuf
    (hf.affine_pullback a ht.ne')
  apply mem_closure_of_tendsto hconv
  exact Eventually.of_forall fun j => ⟨u j, hu j, (hs j).1, (hs j).2, rfl⟩

theorem exists_smooth_graph_approximation (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G) :
    ∃ (u : ℕ → Space d → ℝ) (hu : ∀ n, HasH1Gradient K (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) ∧
      Tendsto (fun n => ofHasH1Gradient (hu n)) atTop (𝓝 (ofHasH1Gradient hf)) := by
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp
    (ofHasH1Gradient_mem_closure_smoothPairs ho hb hc hn hf)
  choose u hu hs hcompact heq using hz
  refine ⟨u, hu, fun n => ⟨hs n, hcompact n⟩, ?_⟩
  exact ht.congr' (Eventually.of_forall heq)

theorem exists_smooth_approximation (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G) :
    ∃ u : ℕ → Space d → ℝ,
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧
        HasH1Gradient K (u n) (gradient (u n))) ∧
      Tendsto (fun n => ∫ x in K, ‖u n x - f x‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x in K, ‖gradient (u n) x - G x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨u, hu, hs, ht⟩ := exists_smooth_graph_approximation ho hb hc hn hf
  exact ⟨u, fun n => ⟨(hs n).1, (hs n).2, hu n⟩, component_errors_tendsto hu hf ht⟩

end Sobolev

namespace WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

theorem graphEquiv_ofHasH1Gradient (w : Weight K) (ho : IsOpen K)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G) :
    graphEquiv w (Sobolev.ofHasH1Gradient hf) = ofHasH1Gradient w hf := by
  apply scalarMap_injective w ho
  apply Lp.ext
  change w.fromBase ℝ (Sobolev.scalarMap K (Sobolev.ofHasH1Gradient hf)) =ᵐ[w.measure]
    scalarMap w (ofHasH1Gradient w hf)
  exact (w.fromBase_ae ℝ _).trans
    ((w.absolutelyContinuous.ae_eq (Sobolev.scalar_ofHasH1Gradient hf)).trans
      (scalar_ofHasH1Gradient w hf).symm)

theorem exists_smooth_graph_approximation (w : Weight K)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G) :
    ∃ (u : ℕ → Space d → ℝ) (hu : ∀ n, HasH1Gradient K (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) ∧
      Tendsto (fun n => ofHasH1Gradient w (hu n)) atTop (𝓝 (ofHasH1Gradient w hf)) := by
  obtain ⟨u, hu, hs, ht⟩ := Sobolev.exists_smooth_graph_approximation ho hb hc hn hf
  refine ⟨u, hu, hs, ?_⟩
  simpa only [Function.comp_def, graphEquiv_ofHasH1Gradient w ho] using
    ((graphEquiv w).continuous.tendsto (Sobolev.ofHasH1Gradient hf)).comp ht

end WeightedSobolev
end HotSpots
