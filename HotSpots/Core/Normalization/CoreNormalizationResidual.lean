import HotSpots.Core.Normalization.CoreNormalizationEnergy
import HotSpots.Core.Normalization.CoreProductLogarithmicGradient

/-! The actual core satisfies the reference product weak equation with an explicit L2 residual. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

def residual {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    (z : Space (n + 1)) : ℝ :=
  inner ℝ (gradientMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val z)
    (gradient (CoreProduct.logarithmicRatio (CoreMixed.parameterFamily ψ β b n)) z)

theorem residual_memLp {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    MemLp (residual hD hψ hb β hn u) 2 (referenceWeight D hn).measure := by
  let V := referenceWeight D hn
  let G := gradientMap V (referencePair hD hψ hb β hn u).val
  let q := CoreProduct.logarithmicRatio (CoreMixed.parameterFamily ψ β b n)
  have hq : ContDiff ℝ 1 q := CoreProduct.logarithmicRatio_contDiff (CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b)
  obtain ⟨M, hM⟩ := (domain_bounded (isBounded_ball (x := (0 : Space n)) (r := 2 * Real.sqrt n))).isCompact_closure.exists_bound_of_continuousOn
    (continuous_gradient hq).continuousOn
  apply (Lp.memLp G).of_le_mul (c := M)
    ((Lp.memLp G).1.inner (continuous_gradient hq).aestronglyMeasurable)
  filter_upwards [V.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hz
  change ‖inner ℝ (G z) (gradient q z)‖ ≤ M * ‖G z‖
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by
    have hh := mul_le_mul_of_nonneg_left (hM z (subset_closure hz)) (norm_nonneg (G z))
    simpa only [mul_comm] using hh)

def residualL2 {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) : ScalarL2 (referenceWeight D hn) :=
  (residual_memLp hD hψ hb β hn u).toLp (residual hD hψ hb β hn u)

theorem residual_weak_equation {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    (v : mixedSpace IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn)) :
    energy (referenceWeight D hn) (referencePair hD hψ hb β hn u).val v.val =
      inner ℝ (CoreMixed.coreValue hD hψ hb β n •
        scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val - residualL2 hD hψ hb β hn u)
        (scalarMap (referenceWeight D hn) v.val) := by
  let W := coreWeight hD hψ hb β n
  let V := referenceWeight D hn
  let a := CoreMixed.parameterFamily ψ β b n
  have ha : ContDiff ℝ 1 a := CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b
  let σ := CoreProduct.inverseRatio IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn) a
  have hσ : ContDiff ℝ 1 σ := CoreProduct.inverseRatio_contDiff IntervalBaseline.length_pos (D / n) hn
    (ProductGaussian.core_radius_pos hn) ha
  obtain ⟨C, D', hσb, hσd⟩ := CoreProduct.inverseRatio_bounds IntervalBaseline.length_pos (D / n) hn
    (ProductGaussian.core_radius_pos hn) ha W
  have hh := mixed_weak_change_density IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W V hσ.contDiffOn hσ.continuous.continuousOn hσb hσd
    (CoreProduct.inverseRatio_density IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)
      W (coreWeight_density hD hψ hb β n)) (gradient (CoreProduct.logarithmicRatio a))
    (Eventually.of_forall (CoreProduct.inverseRatio_gradient IntervalBaseline.length_pos (D / n) hn
      (ProductGaussian.core_radius_pos hn) ha)) u.pair u.eigen (residual_memLp hD hψ hb β hn u) v
  have hR : inner ℝ (residualL2 hD hψ hb β hn u) (scalarMap V v.val) =
      ∫ z, residual hD hψ hb β hn u z * scalarMap V v.val z ∂V.measure := by
    rw [scalar_inner_integral]
    apply integral_congr_ae
    filter_upwards [(residual_memLp hD hψ hb β hn u).coeFn_toLp] with z hz
    exact congrArg (fun r : ℝ => r * scalarMap V v.val z) hz
  rw [inner_sub_left, real_inner_smul_left, hR]
  exact hh

end HotSpots.CoreNormalization
