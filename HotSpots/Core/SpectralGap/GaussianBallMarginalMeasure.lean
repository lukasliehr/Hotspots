import HotSpots.Core.SpectralGap.GaussianBallPartitionRatio
import HotSpots.Core.SpectralGap.ConditionalProbabilityWeights

/-! Identify the normalized partition density change with the actual conditional marginal. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.GaussianBall

variable {n : ℕ} {R A ε b : ℝ} (hR : 0 < R) (hA : 0 < A) (hε : 0 ≤ ε)
    {a : Space n → ℝ} (ha : ContinuousOn a (ball (0 : Space n) R))
    (hb : ∀ y ∈ ball (0 : Space n) R, a y ∈ Icc 2 b)

def marginalProbability : WeightedSobolev.Weight (ball (0 : Space n) R) :=
  ConditionalKernel.marginalProbability hA hε isOpen_ball a ha hb
    (fun y hy => (show ‖y‖ < R by simpa only [mem_ball, dist_zero_right] using hy).le)
    (nonempty_ball.mpr hR)

instance marginalProbability_probability : IsProbabilityMeasure (marginalProbability hR hA hε ha hb).measure :=
  ConditionalKernel.marginalProbability_isProbability _ _ _ _ _ _ _ _

theorem marginalProbability_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space n → E) :
    (∫ y, F y ∂(marginalProbability hR hA hε ha hb).measure) =
      (∫ y in ball (0 : Space n) R, ConditionalKernel.marginalDensity A ε a y)⁻¹ •
        ∫ y in ball (0 : Space n) R, ConditionalKernel.marginalDensity A ε a y • F y := by
  unfold marginalProbability ConditionalKernel.marginalProbability
  rw [BoundedWeight.integral_normalize, ConditionalKernel.marginalWeight_integral]
  have hm := ConditionalKernel.marginalWeight_integral hA hε isOpen_ball a ha hb
    (fun y hy => (show ‖y‖ < R by simpa only [mem_ball, dist_zero_right] using hy).le)
    (fun _ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at hm
  rw [hm]

theorem partitionAverage_volume (hn : 0 < n) :
    partitionAverage n hn hR A ε a = (normalization n R)⁻¹ *
      ∫ y in ball (0 : Space n) R, ConditionalKernel.marginalDensity A ε a y := by
  unfold partitionAverage
  rw [probability_integral]
  rfl

include hR hA hε ha hb in
theorem marginal_mass_pos (hn : 0 < n) :
    0 < ∫ y in ball (0 : Space n) R, ConditionalKernel.marginalDensity A ε a y := by
  have hp := partitionAverage_pos hn hR hA hε ha hb
  rw [partitionAverage_volume hR hn] at hp
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr (normalization_pos hn hR))).mp hp

theorem partitionWeight_integral_eq (hn : 0 < n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space n → E) :
    (∫ y, F y ∂(partitionWeight hn hR hA hε ha hb).measure) =
      ∫ y, F y ∂(marginalProbability hR hA hε ha hb).measure := by
  rw [partitionWeight_integral, probability_integral, marginalProbability_integral,
    partitionAverage_volume hR hn]
  have he : (fun y : Space n => density n y • (ConditionalKernel.partition A ε (a y) • F y)) =
      fun y => ConditionalKernel.marginalDensity A ε a y • F y := by
    funext y
    exact (mul_smul _ _ _).symm
  rw [he, smul_smul]
  congr 1
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ (normalization_pos hn hR).ne', mul_one]

theorem partitionWeight_measure_eq (hn : 0 < n) :
    (partitionWeight hn hR hA hε ha hb).measure = (marginalProbability hR hA hε ha hb).measure := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hh := partitionWeight_integral_eq hR hA hε ha hb hn (s.indicator (fun _ => (1 : ℝ)))
  simpa only [integral_indicator hs, integral_const, smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] using hh

end HotSpots.GaussianBall
