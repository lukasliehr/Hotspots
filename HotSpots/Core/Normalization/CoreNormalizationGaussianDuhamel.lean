import HotSpots.Core.Normalization.GaussianCylinderDensity
import HotSpots.Core.Normalization.CylinderDuhamelPairing
import HotSpots.Core.Normalization.CoreNormalizationResidualBounds

/-! The actual reference residual is dominated by the exceptional indicator in Gaussian Duhamel pairings. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ContDiff
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold CoreParameter GaussianPairing ProductCylinderWeight

theorem residual_indicator_upper (k : ℕ) {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D)
    (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ)
    (u : NormalizedCore hD hψ hb β (show 0 < k + 1 by omega)) {C : ℝ}
    (hR : ∀ᵐ z ∂(referenceWeight D (show 0 < k + 1 by omega)).measure,
      ‖residual hD hψ hb β (by omega) u z‖ ≤ C) :
    ∀ᵐ z ∂(referenceWeight D (show 0 < k + 1 by omega)).measure,
      residualL2 hD hψ hb β (by omega) u z ≤ C *
        CoreProduct.transverseDatum IntervalBaseline.length_pos (D / (k + 1 : ℕ))
          (show 0 < k + 1 by omega) (GaussianBall.radius_pos (by omega))
          (exceptionalIndicator k hψ β GaussianStatistics.baselineExcess b) z := by
  let hn : 0 < k + 1 := by omega
  let V := referenceWeight D hn
  let WI := intervalWeight IntervalBaseline.length_pos 2 (D / (k + 1 : ℕ))
  let WB := GaussianBall.ouWeight hn
  letI : IsProbabilityMeasure WB.measure := GaussianBall.weight_isProbability (k + 1) hn (GaussianBall.radius_pos hn)
  let G := exceptionalIndicator k hψ β GaussianStatistics.baselineExcess b
  have hG := CoreProduct.transverseDatum_ae IntervalBaseline.length_pos (D / (k + 1 : ℕ)) hn
    (GaussianBall.radius_pos hn) G
  have hE := (transverse_weighted WI WB).quasiMeasurePreserving.ae_eq
    (exceptionalIndicator_ae k hψ β GaussianStatistics.baselineExcess b)
  filter_upwards [hR, (residual_memLp hD hψ hb β hn u).coeFn_toLp, hG, hE] with z hR hr hG hE
  change residualL2 hD hψ hb β hn u z = residual hD hψ hb β hn u z at hr
  change G (transverse (k + 1) z) =
    (CoreMass.exceptional ψ β GaussianStatistics.baselineExcess b).indicator (fun _ => (1 : ℝ)) (transverse (k + 1) z) at hE
  rw [hr, hG]
  change residual hD hψ hb β hn u z ≤ C * G (transverse (k + 1) z)
  rw [hE]
  by_cases he : CoreMixed.parameterFamily ψ β b (k + 1) (transverse (k + 1) z) = 2
  · rw [residual_zero hD hψ hb β hn u he]
    have hnot : transverse (k + 1) z ∉ CoreMass.exceptional ψ β GaussianStatistics.baselineExcess b :=
      fun h => h he
    rw [indicator_of_notMem hnot, mul_zero]
  · have hmem : transverse (k + 1) z ∈ CoreMass.exceptional ψ β GaussianStatistics.baselineExcess b := he
    rw [indicator_of_mem hmem, mul_one]
    exact (le_abs_self _).trans hR

theorem gaussian_duhamel_upper (k : ℕ) {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D)
    (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ)
    (u : NormalizedCore hD hψ hb β (show 0 < k + 1 by omega))
    {C B₀ t : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B₀) (ht : 0 ≤ t)
    (hev : CoreMixed.coreValue hD hψ hb β (k + 1) ≤ 2)
    (hR : ∀ᵐ z ∂(referenceWeight D (show 0 < k + 1 by omega)).measure,
      ‖residual hD hψ hb β (by omega) u z‖ ≤ C)
    {v : ℝ≥0} (hv : 0 < v)
    (hforcing : ∀ s ∈ Icc (0 : ℝ) t,
      (∫ y in GaussianBall.ouDomain (k + 1), ProductGaussian.density (k + 1) v y *
        neumannHeat (GaussianBall.ouWeight (n := k + 1) (by omega)) (by omega)
          (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1))
          (GaussianBall.ouDomain_convex (k + 1)) (GaussianBall.ouDomain_nonempty (by omega)) s.toNNReal
          (exceptionalIndicator k hψ β GaussianStatistics.baselineExcess b) y) ≤ B₀) :
    let hn : 0 < k + 1 := by omega
    let V := referenceWeight D hn
    let U := scalarMap V (referencePair hD hψ hb β hn u).val
    inner ℝ (cylinderDensity IntervalBaseline.length_pos (D / (k + 1 : ℕ)) hn v)
      (Real.exp (CoreMixed.coreValue hD hψ hb β (k + 1) * t) •
        mixedHeat IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
          (nonempty_ball.mpr (GaussianBall.radius_pos hn)) V t.toNNReal U - U) ≤
      t * (C * Real.exp (2 * t) * B₀) := by
  let hn : 0 < k + 1 := by omega
  let V := referenceWeight D hn
  let G := exceptionalIndicator k hψ β GaussianStatistics.baselineExcess b
  have hG : ∀ᵐ y ∂(GaussianBall.ouWeight hn).measure, 0 ≤ G y := by
    filter_upwards [exceptionalIndicator_ae k hψ β GaussianStatistics.baselineExcess b] with y hy
    rw [show G y = _ from hy]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  apply mixedHeat_stationary_pairing_bound IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr (GaussianBall.radius_pos hn)) V
    (CoreMixed.coreValue hD hψ hb β (k + 1)) 2 C B₀ (by norm_num) hev hC hB
    (referencePair hD hψ hb β hn u) (residualL2 hD hψ hb β hn u)
    (cylinderDensity IntervalBaseline.length_pos (D / (k + 1 : ℕ)) hn v)
    (CoreProduct.transverseDatum IntervalBaseline.length_pos (D / (k + 1 : ℕ)) hn (GaussianBall.radius_pos hn) G)
    (residual_weak_equation hD hψ hb β hn u) (cylinderDensity_nonneg _ _ _ _)
    (residual_indicator_upper k hD hψ hb β u hR) ht
  intro s hs
  exact (cylinderDensity_transverse_heat_le IntervalBaseline.length_pos (D / (k + 1 : ℕ)) hn hv G hG s.toNNReal).trans (hforcing s hs)

end HotSpots.CoreNormalization
