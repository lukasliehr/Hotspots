import HotSpots.Sobolev.Calculus.WeakTruncation
import HotSpots.Sobolev.Calculus.BoundedMultiplierLimit

/-! Absolute value is continuous in the actual Sobolev graph norm.
At a zero of the limiting scalar, its limiting gradient is zero a.e.,
which supplies convergence despite the discontinuity of the sign coefficient. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.AbsoluteValue

theorem signum_product_tendsto {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → α → ℝ} {g : α → ℝ} {G : ℕ → α → E} {H : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hG : ∀ n, MemLp (G n) 2 μ) (hH : MemLp H 2 μ)
    (hs : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hz : ∀ᵐ x ∂μ, g x = 0 → H x = 0)
    (hv : Tendsto (fun n => ∫ x, ‖G n x - H x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖signum (f n x) • G n x - signum (g x) • H x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  apply L2Composition.bounded_multiplier_product_tendsto
    (fun n => (signum_measurable.comp_aemeasurable (hf n).aemeasurable).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x => signum_norm_le (f n x)) hG hH ?_ hv
  filter_upwards [hs, hz] with x hx hzx
  by_cases hzero : g x = 0
  · simp only [hzx hzero, smul_zero]
    exact tendsto_const_nhds
  · simpa only [Function.comp_def] using ((signum_continuousAt hzero).tendsto.comp hx).smul_const (H x)

theorem abs_lipschitz : LipschitzWith 1 (fun x : ℝ => |x|) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y

end HotSpots.AbsoluteValue

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)}

theorem abs_ofHasH1Gradient_tendsto (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Space d → ℝ} {G : ι → Space d → Space d}
    (hseq : ∀ i, HasH1Gradient K (f i) (G i)) {g : Space d → ℝ} {H : Space d → Space d}
    (hw : HasH1Gradient K g H)
    (ht : Tendsto (fun i => ofHasH1Gradient (hseq i)) l (𝓝 (ofHasH1Gradient hw))) :
    Tendsto (fun i => ofHasH1Gradient ((hseq i).abs ho hbounded hconvex hne))
      l (𝓝 (ofHasH1Gradient (hw.abs ho hbounded hconvex hne))) := by
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have herrors := component_errors_tendsto (fun n => hseq (ns n)) hw (ht.comp hns)
  obtain ⟨ms, hms, hae⟩ := exists_subsequence_ae_of_integral_error
    (fun n => (hseq (ns n)).1) hw.1 herrors.1
  refine ⟨ms, ?_⟩
  apply ofHasH1Gradient_tendsto (fun n => (hseq (ns (ms n))).abs ho hbounded hconvex hne)
    (hw.abs ho hbounded hconvex hne)
  · exact L2Composition.lipschitz_error_tendsto AbsoluteValue.abs_lipschitz
      (fun n => (hseq (ns (ms n))).1) hw.1 (herrors.1.comp hms.tendsto_atTop)
  · exact AbsoluteValue.signum_product_tendsto (fun n => (hseq (ns (ms n))).1.1)
      (fun n => (hseq (ns (ms n))).2.1) hw.2.1 hae
      (hw.zero_on_level ho hbounded hconvex hne 0) (herrors.2.comp hms.tendsto_atTop)

theorem ofHasH1Gradient_hasH1Gradient (ho : IsOpen K) (u : graph K) :
    ofHasH1Gradient (hasH1Gradient u) = u := by
  apply scalarMap_injective ho
  apply Lp.ext
  exact scalar_ofHasH1Gradient (hasH1Gradient u)

def absolute (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty) (u : graph K) : graph K :=
  ofHasH1Gradient ((hasH1Gradient u).abs ho hbounded hconvex hne)

theorem absolute_scalar (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty) (u : graph K) :
    scalarMap K (absolute ho hbounded hconvex hne u) =ᵐ[volume.restrict K] fun x => |scalarMap K u x| :=
  scalar_ofHasH1Gradient _

theorem absolute_gradient (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty) (u : graph K) :
    gradientMap K (absolute ho hbounded hconvex hne u) =ᵐ[volume.restrict K]
      fun x => AbsoluteValue.signum (scalarMap K u x) • gradientMap K u x :=
  gradient_ofHasH1Gradient _

theorem absolute_continuous (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty) : Continuous (absolute ho hbounded hconvex hne) := by
  apply SeqContinuous.continuous
  intro u v huv
  apply abs_ofHasH1Gradient_tendsto ho hbounded hconvex hne
    (fun n => hasH1Gradient (u n)) (hasH1Gradient v)
  simpa only [ofHasH1Gradient_hasH1Gradient ho] using huv

end HotSpots.Sobolev
