import HotSpots.Core.Normalization.GaussianCylinderDensity
import HotSpots.Core.Normalization.GaussianLipschitzPairing
import HotSpots.Core.SpectralGap.IntervalGroundFluxComparison

/-! Rescaled product heat has a uniform Gaussian pairing bound for the actual fiber error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.GaussianPairing
open Cylinder WeightedSobolev ProductCylinderWeight

theorem interval_survival_rescaled_inner {A C t : ℝ} (hA : 0 < A) (ε : ℝ) (ht : 0 < t)
    (hS : ∀ x ∈ Icc 0 A, Real.exp (CoreMixed.baseline hA ε * t) *
      Interval.survivalValue hA (intervalWeight hA 2 ε) t.toNNReal (Real.toNNReal_pos.mpr ht) x ≤ C) :
    Real.exp (CoreMixed.baseline hA ε * t) * inner ℝ (FiniteMean.oneL2 (intervalWeight hA 2 ε).measure)
      (Interval.mixedHeat hA (intervalWeight hA 2 ε) t.toNNReal (FiniteMean.oneL2 (intervalWeight hA 2 ε).measure)) ≤ C := by
  let WI := intervalWeight hA 2 ε
  let T := Interval.mixedHeat hA WI t.toNNReal (FiniteMean.oneL2 WI.measure)
  rw [real_inner_comm, FiniteMean.inner_one_eq_integral, ← integral_const_mul]
  have hi : Integrable (fun x => Real.exp (CoreMixed.baseline hA ε * t) * T x) WI.measure :=
    ((Lp.memLp T).integrable (by norm_num)).const_mul _
  have hae : ∀ᵐ x ∂WI.measure, Real.exp (CoreMixed.baseline hA ε * t) * T x ≤ C := by
    filter_upwards [IntervalPerturbation.probability_survival_ae hA 2 ε t.toNNReal (Real.toNNReal_pos.mpr ht),
      WI.ae_iff.mpr (ae_restrict_mem (Interval.domain_open A).measurableSet)] with x he hx
    change T x = Interval.survivalValue hA WI t.toNNReal (Real.toNNReal_pos.mpr ht) (RealLine.coordinate x) at he
    rw [he]
    exact hS _ (Ioo_subset_Icc_self hx)
  exact (integral_mono_ae hi (integrable_const C) hae).trans_eq (by simp)

private theorem rescaled_pair_algebra {la lb t S B C M : ℝ}
    (hS0 : 0 ≤ S) (hM0 : 0 ≤ M) (hS : Real.exp (lb * t) * S ≤ C) (hB : B ≤ M) :
    Real.exp (la * t) * (S * B) ≤ C * Real.exp ((la - lb) * t) * M := by
  have h₁ := mul_le_mul_of_nonneg_left hB (mul_nonneg (Real.exp_pos (lb * t)).le hS0)
  have h₂ := mul_le_mul_of_nonneg_right hS hM0
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans (by simpa only [mul_assoc] using h₂))
    (Real.exp_pos ((la - lb) * t)).le
  have he : Real.exp (la * t) = Real.exp ((la - lb) * t) * Real.exp (lb * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  nlinarith only [h₃]

theorem cylinderDensity_lipschitz_heat_rescaled (k : ℕ) {A C la t : ℝ} (hA : 0 < A) (ε : ℝ)
    (ht : 0 < t)
    (hS : ∀ x ∈ Icc 0 A, Real.exp (CoreMixed.baseline hA ε * t) *
      Interval.survivalValue hA (intervalWeight hA 2 ε) t.toNNReal (Real.toNNReal_pos.mpr ht) x ≤ C)
    (L : ℝ≥0) (g : C(closure (GaussianBall.ouDomain (k + 1)), ℝ))
    (hg : LipschitzWith L g) (hg0 : ∀ y, 0 ≤ g y) {v : ℝ≥0} (hv : 0 < v) :
    letI : CompactSpace (closure (GaussianBall.ouDomain (k + 1))) :=
      isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded (k + 1)).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain (k + 1))) :=
      ⟨by simpa using (GaussianBall.ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
    let hn : 0 < k + 1 := by omega
    let WB := GaussianBall.ouWeight hn
    let V := CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)
    let f := closureInput WB (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1)) g
    inner ℝ (cylinderDensity hA ε hn v)
      (Real.exp (la * t) • mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _)
        (nonempty_ball.mpr (GaussianBall.radius_pos hn)) V t.toNNReal
          (CoreProduct.transverseDatum hA ε hn (GaussianBall.radius_pos hn) f)) ≤
      C * Real.exp ((la - CoreMixed.baseline hA ε) * t) *
        ((∫ y, f y ∂WB.measure) + 4 * (L : ℝ) * Real.sqrt (k + 1 : ℝ) * Real.exp (-2 * t)) := by
  letI : CompactSpace (closure (GaussianBall.ouDomain (k + 1))) :=
    isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded (k + 1)).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain (k + 1))) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
  let hn : 0 < k + 1 := by omega
  let WB := GaussianBall.ouWeight hn
  let WI := intervalWeight hA 2 ε
  let f := closureInput WB (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1)) g
  letI : IsProbabilityMeasure WB.measure := GaussianBall.weight_isProbability (k + 1) hn (GaussianBall.radius_pos hn)
  let hd := smoothGraphDensity_convex WB isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (GaussianBall.radius_pos hn))
  have hf : ∀ᵐ y ∂WB.measure, 0 ≤ f y := by
    filter_upwards [closureInput_ae WB (GaussianBall.ouDomain_open (k + 1)) (GaussianBall.ouDomain_bounded (k + 1)) g,
      WB.ae_iff.mpr (ae_restrict_mem (GaussianBall.ouDomain_open (k + 1)).measurableSet)] with y he hy
    rw [show f y = closureExtend g y from he, closureExtend_apply _ (subset_closure hy)]
    exact hg0 ⟨y, subset_closure hy⟩
  have hm : 0 ≤ ∫ y, f y ∂WB.measure := integral_nonneg_of_ae hf
  have hmix := densityL2_heat_lipschitz_le k L g hg hg0 hv t.toNNReal
  dsimp only at hmix
  rw [Real.coe_toNNReal t ht.le] at hmix
  dsimp only
  rw [real_inner_smul_right]
  change Real.exp (la * t) * inner ℝ (separated WI WB (FiniteMean.oneL2 WI.measure) (densityL2 hn v))
    (mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr (GaussianBall.radius_pos hn))
      (productWeight WI WB) t.toNNReal (separated WI WB (FiniteMean.oneL2 WI.measure) f)) ≤ _
  rw [mixedHeat_separated WB hA isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (GaussianBall.radius_pos hn)) hn hd, separated_inner]
  exact rescaled_pair_algebra (interval_survival_inner_bounds hA WI t.toNNReal).1 (by positivity)
    (interval_survival_rescaled_inner hA ε ht hS) hmix

end HotSpots.GaussianPairing
