import HotSpots.Core.Normalization.CoreHeatCorrection
import HotSpots.Core.Normalization.GaussianBallOUGradient

/-! The actual Gaussian gradient contraction closes the core-versus-product heat comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.CoreProduct
open Cylinder WeightedSobolev ProductCylinderWeight

theorem gaussian_heat_transverse_comparison (k : ℕ) {A K : ℝ} (hA : 0 < A) (ε : ℝ)
    (W : Weight (domain A (GaussianBall.ouDomain (k + 1)))) {a : Space (k + 1) → ℝ}
    (ha : ContDiff ℝ 1 a)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A (GaussianBall.ouDomain (k + 1)))]
      ConditionalKernel.jointDensity ε a)
    (hK0 : 0 ≤ K) (hbase : ∀ y ∈ GaussianBall.ouDomain (k + 1), 2 ≤ a y)
    (hK : ∀ y ∈ GaussianBall.ouDomain (k + 1), ‖gradient a y‖ ≤ K)
    (L : ℝ≥0) (g : C(closure (GaussianBall.ouDomain (k + 1)), ℝ))
    (hg : LipschitzWith L g) (hg0 : ∀ y, 0 ≤ g y) {t : ℝ} (ht : 0 < t) :
    letI : CompactSpace (closure (GaussianBall.ouDomain (k + 1))) :=
      isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded (k + 1)).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain (k + 1))) :=
      ⟨by simpa using (GaussianBall.ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
    let hn : 0 < k + 1 := by omega
    let hR := GaussianBall.radius_pos hn
    let WB := GaussianBall.ouWeight hn
    let f := closureInput WB (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1)) g
    ∀ᵐ z ∂W.measure,
      mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W t.toNNReal
        ((weight hA ε hn hR).changeL2 W (transverseDatum hA ε hn hR f)) z ≤
      Interval.survivalValue hA (intervalWeight hA 2 ε) t.toNNReal (Real.toNNReal_pos.mpr ht) (axial (k + 1) z) *
        (neumannHeat WB hn isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
          t.toNNReal f (transverse (k + 1) z) + heatCorrection A K L t) := by
  letI : CompactSpace (closure (GaussianBall.ouDomain (k + 1))) :=
    isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded (k + 1)).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain (k + 1))) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
  let hn : 0 < k + 1 := by omega
  let hR := GaussianBall.radius_pos hn
  let WB := GaussianBall.ouWeight hn
  let f := closureInput WB (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1)) g
  have hf : ∀ᵐ y ∂WB.measure, 0 ≤ f y := by
    filter_upwards [closureInput_ae WB (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1)) g,
      WB.ae_iff.mpr (ae_restrict_mem (GaussianBall.ouDomain_open (k + 1)).measurableSet)] with y he hy
    rw [show f y = closureExtend g y from he, closureExtend_apply _ (subset_closure hy)]
    exact hg0 ⟨y, subset_closure hy⟩
  apply heat_transverse_comparison_of_gradient hA ε hn hR W ha hw hK0 L.coe_nonneg hbase hK f hf _ ht
  intro r hr
  have hh := GaussianBall.actual_transverse_ou_gradient k L g hg r.toNNReal (Real.toNNReal_pos.mpr hr)
  change ∀ᵐ y ∂WB.measure,
    ‖gradientMap WB (neumannHeatLift WB hn isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr hR) r.toNNReal (Real.toNNReal_pos.mpr hr) f) y‖ ≤
      (L : ℝ) * Real.exp (-2 * (r.toNNReal : ℝ)) at hh
  rw [Real.coe_toNNReal r hr.le] at hh
  exact hh

end HotSpots.CoreProduct
