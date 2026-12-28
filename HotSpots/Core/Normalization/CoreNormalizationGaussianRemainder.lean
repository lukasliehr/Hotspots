import HotSpots.Core.Normalization.CoreNormalizationPointwiseError
import HotSpots.Core.Normalization.GaussianCylinderHeatMixing
import HotSpots.Core.Normalization.CylinderHeatPairingRemainder

/-! The Gaussian mean of the actual profile remainder is controlled by mixing and the actual Duhamel error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold GaussianPairing ProductCylinderWeight

theorem gaussian_profile_remainder_le {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {L : ℝ≥0} (hL : LipschitzOnWith L u.value (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))))
    {C t err : ℝ} (ht : 0 < t)
    (hgap : 0 ≤ (CoreMixed.coreValue hD hψ hb β n - CoreMixed.baselineSequence D n) * t)
    (hS : ∀ x ∈ Icc 0 4, Real.exp (CoreMixed.baselineSequence D n * t) *
      Interval.survivalValue IntervalBaseline.length_pos (intervalWeight IntervalBaseline.length_pos 2 (D / n))
        t.toNNReal (Real.toNNReal_pos.mpr ht) x ≤ C)
    {v : ℝ≥0} (hv : 0 < v)
    (hDuhamel : inner ℝ (cylinderDensity IntervalBaseline.length_pos (D / n) hn v)
      (Real.exp (CoreMixed.coreValue hD hψ hb β n * t) •
        mixedHeat IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
          (nonempty_ball.mpr (GaussianBall.radius_pos hn)) (referenceWeight D hn) t.toNNReal
          (scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val) -
        scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val) ≤ err) :
    inner ℝ (cylinderDensity IntervalBaseline.length_pos (D / n) hn v)
      (coefficient hD hψ hb β hn u • profileL2 D hn -
        scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val) ≤
      C * Real.exp ((CoreMixed.coreValue hD hψ hb β n - CoreMixed.baselineSequence D n) * t) *
        ((∫ y, fiberError hD hψ hb β hn u y ∂GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn)) +
          4 * (L : ℝ) * Real.sqrt n * Real.exp (-2 * t)) + err := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let n := k + 1
  let V := referenceWeight D hn
  let φ := CoreProduct.groundVector IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)
  let P := scalarMap V φ.val
  have hφ : ∀ w : mixedSpace IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (GaussianBall.radius_pos hn)) V,
      energy V φ.val w.val = CoreMixed.baselineSequence D n * inner ℝ P (scalarMap V w.val) := by
    intro w
    exact (mixedInclusion_energy IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (GaussianBall.radius_pos hn)) V φ w).symm.trans
        ((CoreProduct.groundVector_eigen IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)).2 w)
  have hp0 : ∀ᵐ z ∂V.measure, 0 ≤ P z := by
    filter_upwards [profileL2_ae D hn, V.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hz hzD
    change P z = CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) at hz
    rw [hz]
    exact (CoreMixed.profile_bounds IntervalBaseline.length_pos (D / n) (Ioo_subset_Icc_self hzD.1)).1
  letI : CompactSpace (closure (GaussianBall.ouDomain n)) :=
    isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded n).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain n)) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
  have hmix := cylinderDensity_lipschitz_heat_rescaled k IntervalBaseline.length_pos (D / n) (la := CoreMixed.coreValue hD hψ hb β n)
    ht hS L (fiberClosure hD hψ hb β hn u hL) (fiberClosure_lipschitz hD hψ hb β hn u hL)
      (fiberClosure_nonneg hD hψ hb β hn u hL) hv
  dsimp only at hmix
  rw [fiberClosure_input hD hψ hb β hn u hL, integral_congr_ae (fiberL2_ae hD hψ hb β hn u hL)] at hmix
  have hmix' : inner ℝ (cylinderDensity IntervalBaseline.length_pos (D / n) hn v)
      (Real.exp (CoreMixed.coreValue hD hψ hb β n * t) •
        mixedHeat IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
          (nonempty_ball.mpr (GaussianBall.radius_pos hn)) V t.toNNReal (referenceFiber hD hψ hb β hn u hL)) ≤
      C * Real.exp ((CoreMixed.coreValue hD hψ hb β n - CoreMixed.baselineSequence D n) * t) *
        ((∫ y, fiberError hD hψ hb β hn u y ∂GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn)) +
          4 * (L : ℝ) * Real.sqrt n * Real.exp (-2 * t)) := by
    convert hmix using 1 <;> first | rfl | (simp only [n, CoreMixed.baselineSequence, Nat.cast_add, Nat.cast_one]; rfl)
  exact heat_pairing_remainder_le IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (GaussianBall.radius_pos hn)) V (CoreMixed.baselineSequence D n)
    (CoreMixed.coreValue hD hψ hb β n) (coefficient hD hψ hb β hn u) (coefficient_nonneg hD hψ hb β hn u)
    φ (cylinderDensity IntervalBaseline.length_pos (D / n) hn v)
    (scalarMap V (referencePair hD hψ hb β hn u).val) (referenceFiber hD hψ hb β hn u hL) hφ
    (cylinderDensity_nonneg _ _ _ _) hp0 (reference_profile_lower hD hψ hb β hn u hL) ht.le hgap hDuhamel hmix'

end HotSpots.CoreNormalization
