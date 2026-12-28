import HotSpots.Sobolev.Approximation.AffineL2Continuity
import HotSpots.Sobolev.Approximation.WeakAffinePullback

/-! Convergence of both weak components under contractions tending to the identity. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.ConvexDomain

theorem integral_sq_smul_error_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F f : α → E}
    (hF : MemLp F 2 μ) (hf : MemLp f 2 μ) (c : ℝ) :
    (∫ x, ‖c • F x - f x‖ ^ 2 ∂μ) ≤
      2 * ‖c‖ ^ 2 * (∫ x, ‖F x - f x‖ ^ 2 ∂μ) +
      2 * ‖c - 1‖ ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have he (x : α) : c • f x - f x = (c - 1) • f x := by rw [sub_smul, one_smul]
  have h := integral_sq_triangle (hF.const_smul c) (hf.const_smul c) hf
  simpa only [Pi.smul_apply, ← smul_sub, he, norm_smul, mul_pow,
    integral_const_mul, mul_assoc] using h

theorem smul_error_tendsto {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
    {F : ι → α → E} {f : α → E} (hF : ∀ᶠ i in l, MemLp (F i) 2 μ)
    (hf : MemLp f 2 μ) {c : ι → ℝ} (hc : Tendsto c l (𝓝 1))
    (hconv : Tendsto (fun i => ∫ x, ‖F i x - f x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖c i • F i x - f x‖ ^ 2 ∂μ) l (𝓝 0) := by
  have hz : Tendsto (fun i => ‖c i - 1‖ ^ 2) l (𝓝 0) := by
    simpa using (hc.sub (show Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) from tendsto_const_nhds)).norm.pow 2
  have hb : Tendsto (fun i =>
      2 * ‖c i‖ ^ 2 * (∫ x, ‖F i x - f x‖ ^ 2 ∂μ) +
      2 * ‖c i - 1‖ ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ)) l (𝓝 0) := by
    simpa using (((hc.norm.pow 2).const_mul 2).mul hconv).add
      ((hz.const_mul 2).mul_const (∫ x, ‖f x‖ ^ 2 ∂μ))
  apply squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun x => sq_nonneg _)
    (hF.mono fun i hi => integral_sq_smul_error_le hi hf (c i)) hb

variable {d : ℕ} {K : Set (Space d)}

theorem convex_scaled_gradient_error_tendsto
    [IsFiniteMeasure (volume.restrict K)] (hc : Convex ℝ K)
    {a : Space d} (ha : a ∈ K) {G : Space d → Space d} (hG : MemLp G 2 (volume.restrict K)) :
    Tendsto (fun t => ∫ x in K, ‖t • G (homothety a t x) - G x‖ ^ 2)
      (𝓝[≤] (1 : ℝ)) (𝓝 0) := by
  have hp : ∀ᶠ t in 𝓝[≤] (1 : ℝ), 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
  apply smul_error_tendsto (f := G) (F := fun t => G ∘ homothety a t) ?_ hG
    (show Tendsto (fun t : ℝ => t) (𝓝[≤] (1 : ℝ)) (𝓝 1) from
      tendsto_id.mono_left nhdsWithin_le_nhds) (convex_homothety_error_tendsto hc ha hG)
  filter_upwards [hp, self_mem_nhdsWithin] with t ht ht1
  exact memLp_homothety a ht.ne' (fun x hx => homothety_mem hc ha hx ht.le ht1) hG

theorem convex_pullback_sequence_tendsto [IsFiniteMeasure (volume.restrict K)]
    (hc : Convex ℝ K) {a : Space d} (ha : a ∈ K)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n ∧ t n ≤ 1) (hlim : Tendsto t atTop (𝓝 1)) :
    ∃ h : ∀ n, HasH1Gradient K (f ∘ homothety a (t n))
        (fun x => t n • G (homothety a (t n) x)),
      Tendsto (fun n => Sobolev.ofHasH1Gradient (h n)) atTop (𝓝 (Sobolev.ofHasH1Gradient hf)) := by
  have h n : HasH1Gradient K (f ∘ homothety a (t n))
      (fun x => t n • G (homothety a (t n) x)) :=
    (hf.affine_pullback a (ht n).1.ne').restrict
      (fun x hx => homothety_mem hc ha hx (ht n).1.le (ht n).2)
  have hl : Tendsto t atTop (𝓝[≤] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (ht n).2⟩
  exact ⟨h, Sobolev.ofHasH1Gradient_tendsto h hf
    ((convex_homothety_error_tendsto hc ha hf.1).comp hl)
    ((convex_scaled_gradient_error_tendsto hc ha hf.2.1).comp hl)⟩

end HotSpots.ConvexDomain
