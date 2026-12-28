import HotSpots.Core.SpectralGap.ProductGaussianBallMass
import HotSpots.Core.SpectralGap.GaussianBallIntegration

/-! Conditioning the variance-half product Gaussian gives the actual normalized ball measure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace HotSpots.ProductGaussian

def halfFactor (n : ℕ) : ℝ := ((Real.sqrt Real.pi)⁻¹) ^ n

theorem halfFactor_pos (n : ℕ) : 0 < halfFactor n := by
  unfold halfFactor
  positivity

theorem restrict_half (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    (probability n (1 / 2)).restrict (ball (0 : Space n) R) =
      ENNReal.ofReal (halfFactor n * GaussianBall.normalization n R) •
        GaussianBall.probability n hn hR := by
  rw [probability_eq_density n (by norm_num : (1 / 2 : ℝ≥0) ≠ 0),
    restrict_withDensity measurableSet_ball, GaussianBall.probability_eq_density]
  rw [← withDensity_smul _ (GaussianBall.normalizedDensity_continuous n R).measurable.ennreal_ofReal]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, density_half]
  rw [← ENNReal.ofReal_mul (mul_nonneg (halfFactor_pos n).le (GaussianBall.normalization_pos hn hR).le)]
  apply congrArg ENNReal.ofReal
  unfold halfFactor GaussianBall.normalizedDensity GaussianBall.density
  rw [mul_assoc, ← mul_assoc (GaussianBall.normalization n R),
    mul_inv_cancel₀ (GaussianBall.normalization_pos hn hR).ne', one_mul]

theorem half_ball_measure (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    probability n (1 / 2) (ball (0 : Space n) R) =
      ENNReal.ofReal (halfFactor n * GaussianBall.normalization n R) := by
  have h := congrArg (fun μ : Measure (Space n) => μ univ) (restrict_half n hn hR)
  simpa only [Measure.restrict_apply_univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using h

theorem conditional_half (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    cond (probability n (1 / 2)) (ball (0 : Space n) R) = GaussianBall.probability n hn hR := by
  rw [ProbabilityTheory.cond, half_ball_measure n hn hR, restrict_half n hn hR, smul_smul,
    ENNReal.inv_mul_cancel (by exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (mul_pos (halfFactor_pos n) (GaussianBall.normalization_pos hn hR)))) ENNReal.ofReal_ne_top,
    one_smul]

theorem conditioned_event_bound {n : ℕ} (hn : 0 < n) (E : Set (Space n)) :
    (GaussianBall.probability n hn (core_radius_pos hn)).real E ≤
      (8 / 7 : ℝ) * (probability n (1 / 2)).real E := by
  rw [← conditional_half n hn (core_radius_pos hn)]
  exact CoreMass.conditional_event_bound measurableSet_ball (core_ball_mass hn) E

end HotSpots.ProductGaussian
