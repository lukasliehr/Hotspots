import HotSpots.Core.Normalization.CoreGaussianHeatComparison
import HotSpots.Core.Normalization.GaussianBallLipschitzMixing

/-! The core heat of a transverse Lipschitz datum is bounded by its Gaussian mean and explicit errors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.CoreProduct
open Cylinder WeightedSobolev ProductCylinderWeight

theorem gaussian_heat_transverse_mixing (k : ℕ) {A K : ℝ} (hA : 0 < A) (ε : ℝ)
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
        ((∫ y, f y ∂WB.measure) + 4 * (L : ℝ) * Real.sqrt (k + 1 : ℝ) * Real.exp (-2 * t) + heatCorrection A K L t) := by
  letI : CompactSpace (closure (GaussianBall.ouDomain (k + 1))) :=
    isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded (k + 1)).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain (k + 1))) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
  let hn : 0 < k + 1 := by omega
  let hR := GaussianBall.radius_pos hn
  let WB := GaussianBall.ouWeight hn
  let WI := intervalWeight hA 2 ε
  let V := weight hA ε hn hR
  letI : IsProbabilityMeasure WB.measure := GaussianBall.weight_isProbability (k + 1) hn hR
  have hm := GaussianBall.actual_transverse_lipschitz_mixing k L g hg t.toNNReal
  have hm' := (transverse_weighted WI WB).quasiMeasurePreserving.ae hm
  have hmW : ∀ᵐ z ∂W.measure, _ := W.ae_iff.mpr (V.ae_iff.mp hm')
  have hh := gaussian_heat_transverse_comparison k hA ε W ha hw hK0 hbase hK L g hg hg0 ht
  filter_upwards [hh, hmW, W.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)]
    with z hz hm hzD
  rw [Real.coe_toNNReal t ht.le] at hm
  rw [Real.norm_eq_abs] at hm
  have hnorm := (le_abs_self _).trans hm
  have hS := (Interval.survivalValue_bounds hA WI t.toNNReal (Real.toNNReal_pos.mpr ht)
    (show axial (k + 1) z ∈ Icc 0 A from ⟨hzD.1.1.le, hzD.1.2.le⟩)).1
  apply hz.trans
  apply mul_le_mul_of_nonneg_left _ hS
  linarith

end HotSpots.CoreProduct
