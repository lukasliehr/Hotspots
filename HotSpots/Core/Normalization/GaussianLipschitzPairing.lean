import HotSpots.Core.Normalization.GaussianDensityMass
import HotSpots.Core.Normalization.GaussianBallLipschitzMixing

/-! Gaussian averages of Lipschitz heat data are bounded by the invariant mean and mixing error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.GaussianPairing
open WeightedSobolev

theorem densityL2_heat_lipschitz_le (k : ℕ) (L : ℝ≥0)
    (g : C(closure (GaussianBall.ouDomain (k + 1)), ℝ)) (hg : LipschitzWith L g)
    (hg0 : ∀ y, 0 ≤ g y) {v : ℝ≥0} (hv : 0 < v) (t : ℝ≥0) :
    letI : CompactSpace (closure (GaussianBall.ouDomain (k + 1))) :=
      isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded (k + 1)).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain (k + 1))) :=
      ⟨by simpa using (GaussianBall.ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
    let hn : 0 < k + 1 := by omega
    let W := GaussianBall.ouWeight hn
    let f := closureInput W (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1)) g
    inner ℝ (densityL2 hn v)
      (neumannHeat W hn (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1))
        (GaussianBall.ouDomain_convex (k + 1)) (GaussianBall.ouDomain_nonempty hn) t f) ≤
      (∫ y, f y ∂W.measure) + 4 * (L : ℝ) * Real.sqrt (k + 1 : ℝ) * Real.exp (-2 * (t : ℝ)) := by
  letI : CompactSpace (closure (GaussianBall.ouDomain (k + 1))) :=
    isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded (k + 1)).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain (k + 1))) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
  let hn : 0 < k + 1 := by omega
  let W := GaussianBall.ouWeight hn
  let f := closureInput W (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1)) g
  have hf : ∀ᵐ y ∂W.measure, 0 ≤ f y := by
    filter_upwards [closureInput_ae W (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1)) g,
      W.ae_iff.mpr (ae_restrict_mem (GaussianBall.ouDomain_open (k + 1)).measurableSet)] with y he hy
    rw [show f y = closureExtend g y from he, closureExtend_apply _ (subset_closure hy)]
    exact hg0 ⟨y, subset_closure hy⟩
  have hmean : 0 ≤ ∫ y, f y ∂W.measure := integral_nonneg_of_ae hf
  apply densityL2_inner_le hn hv _ (by positivity)
  have hm := GaussianBall.actual_transverse_lipschitz_mixing k L g hg t
  filter_upwards [hm] with y hy
  rw [Real.norm_eq_abs] at hy
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hy)

end HotSpots.GaussianPairing
