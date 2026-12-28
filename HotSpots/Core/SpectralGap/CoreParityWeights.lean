import HotSpots.Core.SpectralGap.FullConditionalHalf
import HotSpots.Core.SpectralGap.CoreParityConstants
import HotSpots.Core.SpectralGap.CoreVarianceGap
import HotSpots.Core.Potential.CorePotentialRegularity

/-! The actual full and half core probability weights, with exact measure and eigenvalue identifications. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped ContDiff

namespace HotSpots.CoreParity

open Cylinder WeightedSobolev

instance slab_ball_finite (n : ℕ) (a b R : ℝ) :
    IsFiniteMeasure (volume.restrict (slab a b (ball (0 : Space n) R))) :=
  ⟨by
    simpa using (slab_bounded (a := a) (b := b)
      (isBounded_ball (x := (0 : Space n)) (r := R))).measure_lt_top (μ := volume)⟩

instance core_finite (n : ℕ) : IsFiniteMeasure (volume.restrict (CorePotential.core n)) :=
  slab_ball_finite n (-4) 4 (2 * Real.sqrt n)

theorem full_volume_ne_zero {n : ℕ} (hn : 0 < n) :
    volume.restrict (CorePotential.core n) ≠ 0 :=
  open_domain_measure_ne_zero (slab_open isOpen_ball)
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))

theorem half_volume_ne_zero {n : ℕ} (hn : 0 < n) :
    volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))) ≠ 0 :=
  open_domain_measure_ne_zero (domain_open isOpen_ball)
    (domain_nonempty IntervalBaseline.length_pos (nonempty_ball.mpr (CoreMarginal.radius_pos hn)))

variable {D b : ℝ} (hD : 0 < D) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ)

def fullWeight (n : ℕ) : Weight (CorePotential.core n) :=
  ConditionalKernel.fullWeight IntervalBaseline.length_pos (div_nonneg hD.le (Nat.cast_nonneg n))
    isOpen_ball (CoreMixed.parameterFamily ψ β b n)
    (CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b).continuous.continuousOn
    (fun y _ => CoreMixed.parameterFamily_range ψ β hb n y)
    (fun y hy => (show ‖y‖ < 2 * Real.sqrt n by simpa only [mem_ball, dist_zero_right] using hy).le)

def probability {n : ℕ} (hn : 0 < n) : Weight (CorePotential.core n) :=
  (fullWeight hD hψ hb β n).normalize (full_volume_ne_zero hn)

def halfProbability {n : ℕ} (hn : 0 < n) : Weight (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))) :=
  (positiveWeight IntervalBaseline.length_pos (fullWeight hD hψ hb β n)).normalize (half_volume_ne_zero hn)

instance probability_isProbability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (probability hD hψ hb β hn).measure :=
  BoundedWeight.probabilityMeasure_normalize _ _

instance halfProbability_isProbability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (halfProbability hD hψ hb β hn).measure :=
  BoundedWeight.probabilityMeasure_normalize _ _

theorem fullWeight_symmetry (n : ℕ) :
    (fun z => (fullWeight hD hψ hb β n).density (reflection n z)) =ᵐ[
      volume.restrict (CorePotential.core n)] (fullWeight hD hψ hb β n).density :=
  ConditionalKernel.fullWeight_symmetry _ _ _ _ _ _ _

theorem fullWeight_density (n : ℕ) (z : Space (n + 1)) :
    ((fullWeight hD hψ hb β n).density z : ℝ) =
      Real.exp (-CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z) := by
  calc
    _ = ConditionalKernel.fullDensity (D / (n : ℝ)) (CoreMixed.parameterFamily ψ β b n) z :=
      Real.coe_toNNReal _ (ConditionalKernel.fullDensity_pos _ _ _).le
    _ = _ := by
      unfold ConditionalKernel.fullDensity ConditionalKernel.gaussianFactor IntervalPerturbation.density
        CorePotential.potential CorePotential.productPotential CoreMixed.parameterFamily
      rw [← Real.exp_add, sq_abs]
      congr 1
      ring

theorem halfProbability_measure {n : ℕ} (hn : 0 < n) :
    (halfProbability hD hψ hb β hn).measure =
      (CoreVariance.probability hn hD
        (CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b).continuous.continuousOn
        (fun y _ => CoreMixed.parameterFamily_range ψ β hb n y)).measure :=
  ConditionalKernel.normalized_positive_fullWeight_measure _ _ _ _ _ _ _ (half_volume_ne_zero hn)

theorem half_mixedValue {n : ℕ} (hn : 0 < n) :
    mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) (halfProbability hD hψ hb β hn) 0 =
        CoreMixed.coreValue hD.le hψ hb β n := by
  have h := ConditionalKernel.normalized_positive_fullWeight_mixedValue
    IntervalBaseline.length_pos (div_nonneg hD.le (Nat.cast_nonneg n)) isOpen_ball
    (CoreMixed.parameterFamily ψ β b n)
    (CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b).continuous.continuousOn
    (fun y _ => CoreMixed.parameterFamily_range ψ β hb n y)
    (fun y hy => (show ‖y‖ < 2 * Real.sqrt n by simpa only [mem_ball, dist_zero_right] using hy).le)
    isBounded_ball (convex_ball _ _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) (half_volume_ne_zero hn) 0
  refine h.trans ?_
  rw [CoreMixed.coreValue, CoreMixed.sequenceValue, dif_pos hn]
  rfl

end HotSpots.CoreParity
