import HotSpots.Core.ProductMixing.GaussianHeatPairing

/-! The Gaussian density ratio as a fixed L2 test, without auxiliary compactness parameters. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal
namespace HotSpots.GaussianPairing
open WeightedSobolev

def densityL2 {n : ℕ} (hn : 0 < n) (v : ℝ≥0) : ScalarL2 (GaussianBall.ouWeight hn) :=
  letI : CompactSpace (closure (GaussianBall.ouDomain n)) :=
    isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded n).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain n)) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
  closureInput (GaussianBall.ouWeight hn) (GaussianBall.ouDomain_open n) (GaussianBall.ouDomain_bounded n)
    (closureDensityRatio n (GaussianBall.radius n) v)

theorem densityL2_ae {n : ℕ} (hn : 0 < n) (v : ℝ≥0) :
    densityL2 hn v =ᵐ[(GaussianBall.ouWeight hn).measure] densityRatio n (GaussianBall.radius n) v := by
  let W := GaussianBall.ouWeight hn
  letI : CompactSpace (closure (GaussianBall.ouDomain n)) :=
    isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded n).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain n)) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
  filter_upwards [closureInput_ae W (GaussianBall.ouDomain_open n) (GaussianBall.ouDomain_bounded n)
      (closureDensityRatio n (GaussianBall.radius n) v),
    W.ae_iff.mpr (ae_restrict_mem (GaussianBall.ouDomain_open n).measurableSet)] with y he hy
  exact he.trans (closureExtend_apply _ (subset_closure hy))

theorem densityL2_nonneg {n : ℕ} (hn : 0 < n) (v : ℝ≥0) :
    ∀ᵐ y ∂(GaussianBall.ouWeight hn).measure, 0 ≤ densityL2 hn v y := by
  filter_upwards [densityL2_ae hn v] with y hy
  rw [hy]
  exact (densityRatio_pos n (GaussianBall.radius n) v y).le

theorem densityL2_inner {n : ℕ} (hn : 0 < n) {v : ℝ≥0} (hv : 0 < v)
    (f : ScalarL2 (GaussianBall.ouWeight hn)) :
    inner ℝ (densityL2 hn v) f = ∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y * f y :=
  closureDensityRatio_inner_eq_gaussian_integral hn hv f

end HotSpots.GaussianPairing
