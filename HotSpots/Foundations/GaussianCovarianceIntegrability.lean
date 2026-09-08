import HotSpots.Foundations.GaussianMovingFrame

/-! Uniform Gaussian domination for the covariance interpolation and its moving frame. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.StandardGaussian

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem lipschitz_growth_of_norm_le (hf : LipschitzWith L f) {x : Space d} {R : ℝ}
    (hR : ‖x‖ ≤ R) : ‖f x‖ ≤ (‖f 0‖ + (L : ℝ)) * (1 + R) := by
  have hRn : 0 ≤ R := (norm_nonneg x).trans hR
  have hh := (lipschitz_growth hf x).trans
    (show ‖f 0‖ + (L : ℝ) * ‖x‖ ≤ ‖f 0‖ + (L : ℝ) * R by gcongr)
  nlinarith [norm_nonneg (f 0), L.coe_nonneg]

def covarianceIntegrand (f : Space d → ℝ) (t : ℝ) (z : Space d × Space d) : ℝ :=
  f z.1 * f (rotatedFirst d t z)

def covarianceDerivative (f : Space d → ℝ) (t : ℝ) (z : Space d × Space d) : ℝ :=
  f z.1 * fderiv ℝ f (rotatedFirst d t z) (rotatedVelocity d t z)

def movingDerivative (f : Space d → ℝ) (t : ℝ) (z : Space d × Space d) : ℝ :=
  inner ℝ z.2 (gradient f z.1) * f (Real.cos t • z.1 + (-Real.sin t) • z.2)

def movingGradientPair (f : Space d → ℝ) (t : ℝ) (z : Space d × Space d) : ℝ :=
  fderiv ℝ f (Real.cos t • z.1 + (-Real.sin t) • z.2) (gradient f z.1)

def gradientPair (f : Space d → ℝ) (t : ℝ) (z : Space d × Space d) : ℝ :=
  inner ℝ (gradient f z.1) (gradient f (rotatedFirst d t z))

theorem covarianceIntegrand_continuous (hf : Continuous f) (t : ℝ) :
    Continuous (covarianceIntegrand f t) :=
  (hf.comp continuous_fst).mul (hf.comp (rotatedFirst_continuous d t))

theorem covarianceDerivative_continuous (hf : ContDiff ℝ 1 f) (t : ℝ) :
    Continuous (covarianceDerivative f t) :=
  (hf.continuous.comp continuous_fst).mul
    (((hf.continuous_fderiv one_ne_zero).comp (rotatedFirst_continuous d t)).clm_apply
      (rotatedVelocity_continuous d t))

theorem covarianceIntegrand_bound (hL : LipschitzWith L f) (t : ℝ) (z : Space d × Space d) :
    ‖covarianceIntegrand f t z‖ ≤ (‖f 0‖ + (L : ℝ)) ^ 2 * (1 + (‖z.1‖ + ‖z.2‖)) ^ 2 := by
  have h₁ := lipschitz_growth_of_norm_le hL (show ‖z.1‖ ≤ ‖z.1‖ + ‖z.2‖ by linarith [norm_nonneg z.2])
  have h₂ := lipschitz_growth_of_norm_le hL (norm_rotatedFirst_le t z)
  rw [covarianceIntegrand, norm_mul]
  calc
    _ ≤ ((‖f 0‖ + (L : ℝ)) * (1 + (‖z.1‖ + ‖z.2‖))) *
        ((‖f 0‖ + (L : ℝ)) * (1 + (‖z.1‖ + ‖z.2‖))) := by gcongr
    _ = _ := by ring

theorem covarianceDerivative_bound (hL : LipschitzWith L f) (t : ℝ) (z : Space d × Space d) :
    ‖covarianceDerivative f t z‖ ≤
      ((‖f 0‖ + (L : ℝ)) * (L : ℝ)) * (1 + (‖z.1‖ + ‖z.2‖)) ^ 2 := by
  have h₁ := lipschitz_growth_of_norm_le hL (show ‖z.1‖ ≤ ‖z.1‖ + ‖z.2‖ by linarith [norm_nonneg z.2])
  have h₂ : ‖fderiv ℝ f (rotatedFirst d t z) (rotatedVelocity d t z)‖ ≤
      (L : ℝ) * (1 + (‖z.1‖ + ‖z.2‖)) := by
    apply (lipschitz_fderiv_bound hL _ _).trans
    gcongr
    exact (norm_rotatedVelocity_le d t z).trans (by linarith)
  rw [covarianceDerivative, norm_mul]
  calc
    _ ≤ ((‖f 0‖ + (L : ℝ)) * (1 + (‖z.1‖ + ‖z.2‖))) *
        ((L : ℝ) * (1 + (‖z.1‖ + ‖z.2‖))) := by gcongr
    _ = _ := by ring

theorem covarianceIntegrand_integrable (hL : LipschitzWith L f) (t : ℝ) :
    Integrable (covarianceIntegrand f t) ((probability d).prod (probability d)) :=
  product_polynomial_bound_integrable
    (covarianceIntegrand_continuous hL.continuous t).aestronglyMeasurable
    (covarianceIntegrand_bound hL t)

theorem covarianceDerivative_integrable (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) (t : ℝ) :
    Integrable (covarianceDerivative f t) ((probability d).prod (probability d)) :=
  product_polynomial_bound_integrable
    (covarianceDerivative_continuous hf t).aestronglyMeasurable
    (covarianceDerivative_bound hL t)

theorem gradientPair_continuous (hf : ContDiff ℝ 1 f) (t : ℝ) :
    Continuous (gradientPair f t) :=
  ((continuous_gradient hf).comp continuous_fst).inner
    ((continuous_gradient hf).comp (rotatedFirst_continuous d t))

theorem gradientPair_bound (hL : LipschitzWith L f) (t : ℝ) (z : Space d × Space d) :
    ‖gradientPair f t z‖ ≤ (L : ℝ) ^ 2 := by
  apply (norm_inner_le_norm _ _).trans
  calc
    ‖gradient f z.1‖ * ‖gradient f (rotatedFirst d t z)‖ ≤ (L : ℝ) * (L : ℝ) := by
      gcongr <;> exact LipschitzAnalysis.norm_gradient_le hL _
    _ = _ := by ring

theorem gradientPair_integrable (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) (t : ℝ) :
    Integrable (gradientPair f t) ((probability d).prod (probability d)) :=
  Integrable.of_bound (gradientPair_continuous hf t).aestronglyMeasurable ((L : ℝ) ^ 2)
    (Eventually.of_forall (gradientPair_bound hL t))

end HotSpots.StandardGaussian
