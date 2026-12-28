import HotSpots.Sobolev.Approximation.ConvexSmoothDensity
import HotSpots.Core.SpectralGap.ProbabilityVariance
import HotSpots.Sobolev.Cylinder.SobolevNormFormula

/-! Transfer a variance bound on ambient smooth compact functions to every original weak pair. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots

theorem compact_contDiff_lipschitz {d : ℕ} {f : Space d → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : ∃ L : ℝ≥0, LipschitzWith L f := by
  have hcompact : HasCompactSupport (fderiv ℝ f) := hc.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨L, lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable one_ne_zero) ?_⟩
  intro x
  exact_mod_cast (hC x).trans (le_max_left C 0)

namespace ProbabilityVariance

theorem norm_center_eq_variance {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖FiniteMean.center μ (hf.toLp f)‖ ^ 2 = variance μ f := by
  rw [FiniteMean.norm_center_toLp_sq, variance_eq_centered hf]
  simp only [FiniteMean.mean, measureReal_def, measure_univ, ENNReal.toReal_one, inv_one, one_mul]

theorem hasVarianceBound_of_smooth {d : ℕ} {K : Set (Space d)}
    (W : WeightedSobolev.Weight K) [IsProbabilityMeasure W.measure]
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hne : K.Nonempty)
    {C : ℝ} (hsmooth : ∀ f : Space d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      variance W.measure f ≤ C * ∫ x, ‖gradient f x‖ ^ 2 ∂W.measure) :
    HasVarianceBound W C := by
  intro f G hf
  obtain ⟨u, hu, hs, ht⟩ := WeightedSobolev.exists_smooth_graph_approximation W ho hb hc hne hf
  have hscalar : Tendsto (fun j => (W.memLp_iff.mpr (hu j).1).toLp (u j)) atTop
      (𝓝 ((W.memLp_iff.mpr hf.1).toLp f)) :=
    ((WeightedSobolev.scalarMap W).continuous.tendsto (WeightedSobolev.ofHasH1Gradient W hf)).comp ht
  have hgradient : Tendsto (fun j => (W.memLp_iff.mpr (hu j).2.1).toLp (gradient (u j))) atTop
      (𝓝 ((W.memLp_iff.mpr hf.2.1).toLp G)) :=
    ((WeightedSobolev.gradientMap W).continuous.tendsto (WeightedSobolev.ofHasH1Gradient W hf)).comp ht
  have hcenter := ((FiniteMean.center W.measure).continuous.tendsto
    ((W.memLp_iff.mpr hf.1).toLp f)).comp hscalar
  have hleft : Tendsto (fun j => variance W.measure (u j)) atTop (𝓝 (variance W.measure f)) := by
    simpa only [Function.comp_def, norm_center_eq_variance] using hcenter.norm.pow 2
  have hright : Tendsto (fun j => ∫ x, ‖gradient (u j) x‖ ^ 2 ∂W.measure) atTop
      (𝓝 (∫ x, ‖G x‖ ^ 2 ∂W.measure)) := by
    simpa only [Sobolev.norm_toLp_sq] using hgradient.norm.pow 2
  exact le_of_tendsto_of_tendsto hleft (hright.const_mul C)
    (Eventually.of_forall fun j => hsmooth (u j) (hs j).1 (hs j).2)

end ProbabilityVariance
end HotSpots
