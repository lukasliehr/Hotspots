import HotSpots.Core.SpectralGap.GaussianBallMarginalMeasure

/-! Apply the checked logarithmic density perturbation to the actual ball marginal. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.GaussianBall

theorem marginal_variance_gap {n : ℕ} (hn : 2 ≤ n) {R A ε b K s : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hε : 0 ≤ ε) {a : Space n → ℝ}
    (ha : ContDiffOn ℝ 1 a (ball (0 : Space n) R))
    (hb : ∀ y ∈ ball (0 : Space n) R, a y ∈ Icc 2 b)
    (hK : 0 ≤ K) (hg : ∀ y ∈ ball (0 : Space n) R, ‖gradient a y‖ ≤ K)
    (hs : 0 < s) (hd : 0 < 1 - gapConstant n * (A * K) ^ 2 / 4 * (2 + s⁻¹)) :
    ProbabilityVariance.HasVarianceBound (marginalProbability hR hA hε ha.continuousOn hb)
      (gapConstant n * (1 + s) / (1 - gapConstant n * (A * K) ^ 2 / 4 * (2 + s⁻¹))) := by
  have hn₀ : 0 < n := by omega
  have hC : 0 < gapConstant n := lt_of_lt_of_le (by norm_num) (gapConstant_ge_half hn)
  have hm := partitionAverage_pos hn₀ hR hA hε ha.continuousOn hb
  have hh := partitionRatio_contDiffOn hn₀ hR (A := A) (ε := ε) ha
  have hp := DensityChange.small_log_gradient_gap (weight n hn₀ hR) isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr hR) (partitionRatio n hn₀ hR A ε a) hh
    (mul_pos (inv_pos.mpr hm) (mul_pos hA (Real.exp_pos _)))
    (fun _ hy => partitionRatio_lower hn₀ hR hA hε ha.continuousOn hb hy)
    (fun _ hy => partitionRatio_upper hn₀ hR hA hε ha.continuousOn hb hy)
    (partitionRatio_integral hn₀ hR hA hε ha.continuousOn hb)
    (mul_nonneg hA.le hK)
    (fun y hy => partitionRatio_log_gradient hn₀ hR hA hε ha.continuousOn hb hy ha (hg y hy))
    hC (hasVarianceBound hn hR) hs hd
  intro f G hf
  have hbound : ProbabilityVariance.variance (partitionWeight hn₀ hR hA hε ha.continuousOn hb).measure f ≤
      (gapConstant n * (1 + s) / (1 - gapConstant n * (A * K) ^ 2 / 4 * (2 + s⁻¹))) *
        ∫ y, ‖G y‖ ^ 2 ∂(partitionWeight hn₀ hR hA hε ha.continuousOn hb).measure := hp f G hf
  rwa [partitionWeight_measure_eq hR hA hε ha.continuousOn hb hn₀] at hbound

end HotSpots.GaussianBall
