import HotSpots.Foundations.GaussianCovarianceIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the actual covariance expectation using a uniform integrable bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.StandardGaussian

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

def covariance (f : Space d → ℝ) (t : ℝ) : ℝ :=
  ∫ z, covarianceIntegrand f t z ∂(probability d).prod (probability d)

theorem covarianceIntegrand_hasDerivAt (hf : Differentiable ℝ f) (t : ℝ)
    (z : Space d × Space d) :
    HasDerivAt (fun s => covarianceIntegrand f s z) (covarianceDerivative f t z) t := by
  exact ((hf (rotatedFirst d t z)).hasFDerivAt.comp_hasDerivAt t
    (rotatedFirst_hasDerivAt d z t)).const_mul (f z.1)

theorem covariance_hasDerivAt (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) (t : ℝ) :
    HasDerivAt (covariance f)
      ((-Real.sin t) * ∫ z, gradientPair f t z ∂(probability d).prod (probability d)) t := by
  let B : Space d × Space d → ℝ := fun z =>
    ((‖f 0‖ + (L : ℝ)) * (L : ℝ)) * (1 + (‖z.1‖ + ‖z.2‖)) ^ 2
  have hB : Integrable B ((probability d).prod (probability d)) := by
    apply product_polynomial_bound_integrable (N := 2)
      (C := (‖f 0‖ + (L : ℝ)) * (L : ℝ)) (by dsimp [B]; fun_prop)
    intro z
    exact le_of_eq (Real.norm_of_nonneg (by dsimp [B]; positivity))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (probability d).prod (probability d)) (F := covarianceIntegrand f)
    (F' := covarianceDerivative f) (s := univ) (x₀ := t) (bound := B) univ_mem
    (Eventually.of_forall fun s => (covarianceIntegrand_continuous hf.continuous s).aestronglyMeasurable)
    (covarianceIntegrand_integrable hL t) (covarianceDerivative_continuous hf t).aestronglyMeasurable
    (Eventually.of_forall fun z s _ => covarianceDerivative_bound hL s z) hB
    (Eventually.of_forall fun z s _ => covarianceIntegrand_hasDerivAt (hf.differentiable one_ne_zero) s z)
  rw [covarianceDerivative_integral hf hL t] at h
  exact h.2

theorem covariance_zero : covariance f 0 = ∫ x, (f x) ^ 2 ∂probability d := by
  unfold covariance
  simp only [covarianceIntegrand, rotatedFirst, Real.cos_zero, one_smul, Real.sin_zero,
    zero_smul, add_zero, ← sq]
  simpa using integral_fun_fst (μ := probability d) (ν := probability d) (fun x => (f x) ^ 2)

theorem covariance_pi_div_two :
    covariance f (Real.pi / 2) = (∫ x, f x ∂probability d) ^ 2 := by
  unfold covariance
  simp only [covarianceIntegrand, rotatedFirst, Real.cos_pi_div_two, zero_smul,
    Real.sin_pi_div_two, one_smul, zero_add]
  rw [integral_prod_mul, sq]

end HotSpots.StandardGaussian
