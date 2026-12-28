import HotSpots.Sobolev.Approximation.SobolevConvergence

/-! Closing the exact weak graph using convergence of the two raw L2
components, and extracting a.e. convergence from scalar L2 approximation. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Sobolev

theorem toLp_tendsto_of_integral_error {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : Filter ι}
    {f : ι → α → E} {g : α → E} (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun i => ∫ x, ‖f i x - g x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Tendsto (fun i => ‖(hf i).toLp (f i) - hg.toLp g‖ ^ 2) l (𝓝 0) := by
    simpa only [norm_toLp_sub_sq] using ht
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem exists_subsequence_ae_of_integral_error {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → α → E} {g : α → E} (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun i => ∫ x, ‖f i x - g x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) := by
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    (toLp_tendsto_of_integral_error hf hg ht)).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hlim, ae_all_iff.mpr (fun i => (hf i).coeFn_toLp), hg.coeFn_toLp] with x hx hfx hgx
  simpa only [hfx, hgx] using hx

theorem hasH1Gradient_of_integral_tendsto {d : ℕ} {K : Set (Space d)} {ι : Type*}
    {l : Filter ι} [NeBot l] {f : ι → Space d → ℝ} {G : ι → Space d → Space d}
    (hseq : ∀ i, HasH1Gradient K (f i) (G i)) {g : Space d → ℝ} {H : Space d → Space d}
    (hg : MemLp g 2 (volume.restrict K)) (hH : MemLp H 2 (volume.restrict K))
    (hs : Tendsto (fun i => ∫ x in K, ‖f i x - g x‖ ^ 2) l (𝓝 0))
    (hv : Tendsto (fun i => ∫ x in K, ‖G i x - H x‖ ^ 2) l (𝓝 0)) :
    HasH1Gradient K g H := by
  let z : Ambient K := WithLp.toLp 2 (hg.toLp g, hH.toLp H)
  have hz : Tendsto (fun i => (ofHasH1Gradient (hseq i)).val) l (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hsquared : Tendsto (fun i => ‖(ofHasH1Gradient (hseq i)).val - z‖ ^ 2) l (𝓝 0) := by
      have he (i : ι) : ‖(ofHasH1Gradient (hseq i)).val - z‖ ^ 2 =
          (∫ x in K, ‖f i x - g x‖ ^ 2) + (∫ x in K, ‖G i x - H x‖ ^ 2) := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(hseq i).1.toLp (f i) - hg.toLp g‖ ^ 2 +
          ‖(hseq i).2.1.toLp (G i) - hH.toLp H‖ ^ 2 = _
        rw [norm_toLp_sub_sq, norm_toLp_sub_sq]
      simpa only [he, zero_add] using hs.add hv
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsquared.sqrt
  have hm : z ∈ graph K := (graph_isClosed K).mem_of_tendsto hz
    (Eventually.of_forall fun i => (ofHasH1Gradient (hseq i)).property)
  exact ((mem_graph_iff z).mp hm).congr hg.coeFn_toLp hH.coeFn_toLp

end HotSpots.Sobolev
