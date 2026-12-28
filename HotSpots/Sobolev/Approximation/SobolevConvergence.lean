import HotSpots.Sobolev.WeakGradient.DomainSobolev
import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Exact component-integral criteria for convergence in the constructed weak graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Sobolev

theorem norm_toLp_sub_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with x hsub hfx hgx
  rw [hsub]
  change ‖hf.toLp f x - hg.toLp g x‖ ^ 2 = _
  rw [hfx, hgx]

variable {d : ℕ} {K : Set (Space d)}

theorem norm_ofHasH1Gradient_sub_sq {f g : Space d → ℝ} {G H : Space d → Space d}
    (hf : HasH1Gradient K f G) (hg : HasH1Gradient K g H) :
    ‖ofHasH1Gradient hf - ofHasH1Gradient hg‖ ^ 2 =
      (∫ x in K, ‖f x - g x‖ ^ 2) + (∫ x in K, ‖G x - H x‖ ^ 2) := by
  change ‖(ofHasH1Gradient hf - ofHasH1Gradient hg).val‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖hf.1.toLp f - hg.1.toLp g‖ ^ 2 + ‖hf.2.1.toLp G - hg.2.1.toLp H‖ ^ 2 = _
  rw [norm_toLp_sub_sq, norm_toLp_sub_sq]

theorem ofHasH1Gradient_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → Space d → ℝ} {G : ι → Space d → Space d}
    (hf : ∀ i, HasH1Gradient K (f i) (G i))
    {g : Space d → ℝ} {H : Space d → Space d} (hg : HasH1Gradient K g H)
    (hscalar : Tendsto (fun i => ∫ x in K, ‖f i x - g x‖ ^ 2) l (𝓝 0))
    (hgradient : Tendsto (fun i => ∫ x in K, ‖G i x - H x‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun i => ofHasH1Gradient (hf i)) l (𝓝 (ofHasH1Gradient hg)) := by
  have hs : Tendsto (fun i => ‖ofHasH1Gradient (hf i) - ofHasH1Gradient hg‖ ^ 2) l (𝓝 0) := by
    simpa only [norm_ofHasH1Gradient_sub_sq, zero_add] using hscalar.add hgradient
  have hn : Tendsto (fun i => ‖ofHasH1Gradient (hf i) - ofHasH1Gradient hg‖) l (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

theorem component_errors_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → Space d → ℝ} {G : ι → Space d → Space d}
    (hf : ∀ i, HasH1Gradient K (f i) (G i))
    {g : Space d → ℝ} {H : Space d → Space d} (hg : HasH1Gradient K g H)
    (ht : Tendsto (fun i => ofHasH1Gradient (hf i)) l (𝓝 (ofHasH1Gradient hg))) :
    Tendsto (fun i => ∫ x in K, ‖f i x - g x‖ ^ 2) l (𝓝 0) ∧
      Tendsto (fun i => ∫ x in K, ‖G i x - H x‖ ^ 2) l (𝓝 0) := by
  have hs : Tendsto (fun i =>
      (∫ x in K, ‖f i x - g x‖ ^ 2) + (∫ x in K, ‖G i x - H x‖ ^ 2)) l (𝓝 0) := by
    simpa only [norm_ofHasH1Gradient_sub_sq, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2
  constructor
  · exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) hs
  · exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) hs

end HotSpots.Sobolev
