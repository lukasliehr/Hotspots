import HotSpots.Foundations.GaussianCovarianceEnergy
import HotSpots.Foundations.ProbabilityVariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The sharp Gaussian variance inequality for C1 Lipschitz functions

The covariance interpolation is differentiated under an integrable uniform
bound. A rotating frame gives its derivative by a single Gaussian integration
by parts, without a Hessian. Young's inequality and the two Gaussian marginal
laws bound the gradient correlation by the energy. The fundamental theorem
then gives the exact constant one. This is stronger than the selected C2
bounded-first-and-second-derivative proof unit.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.StandardGaussian

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem lipschitz_memLp_two (hL : LipschitzWith L f) : MemLp f 2 (probability d) := by
  apply (memLp_two_iff_integrable_sq hL.continuous.aestronglyMeasurable).mpr
  apply polynomial_bound_integrable (N := 2) (C := (‖f 0‖ + (L : ℝ)) ^ 2)
    (hL.continuous.pow 2).aestronglyMeasurable
  intro x
  change ‖f x ^ 2‖ ≤ _
  rw [norm_pow]
  calc
    ‖f x‖ ^ 2 ≤ ((‖f 0‖ + (L : ℝ)) * (1 + ‖x‖)) ^ 2 := by
      gcongr
      exact lipschitz_growth_of_norm_le hL (le_refl ‖x‖)
    _ = _ := by ring

theorem poincare_contDiff_lipschitz (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    ProbabilityVariance.variance (probability d) f ≤ ∫ x, ‖gradient f x‖ ^ 2 ∂probability d := by
  let E : ℝ → ℝ := fun t => ∫ z, gradientPair f t z ∂(probability d).prod (probability d)
  let A : ℝ := ∫ x, ‖gradient f x‖ ^ 2 ∂probability d
  have hE : Continuous E := gradientPair_integral_continuous hf hL
  have hB : Continuous (fun t => Real.sin t * E t) := Real.continuous_sin.mul hE
  have hderiv (t : ℝ) : HasDerivAt (fun s => -covariance f s) (Real.sin t * E t) t := by
    have h := (covariance_hasDerivAt hf hL t).neg
    have he : -((-Real.sin t) * ∫ z, gradientPair f t z ∂(probability d).prod (probability d)) =
        Real.sin t * E t := by dsimp [E]; ring
    rw [he] at h
    exact h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := Real.pi / 2) (fun t _ => hderiv t) (hB.intervalIntegrable _ _)
  rw [covariance_zero, covariance_pi_div_two] at hFTC
  have hAB : 0 ≤ Real.pi / 2 := by positivity
  change ProbabilityVariance.variance (probability d) f ≤ A
  calc
    _ = ∫ t in 0..Real.pi / 2, Real.sin t * E t := by
      unfold ProbabilityVariance.variance
      linarith
    _ ≤ ∫ t in 0..Real.pi / 2, Real.sin t * A := by
      apply intervalIntegral.integral_mono_on hAB (hB.intervalIntegrable _ _)
        ((Real.continuous_sin.mul continuous_const).intervalIntegrable _ _)
      intro t ht
      apply mul_le_mul_of_nonneg_left (gradientPair_integral_le_energy hf hL t)
      exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
    _ = A := by
      rw [intervalIntegral.integral_mul_const, integral_sin, Real.cos_zero, Real.cos_pi_div_two]
      ring

theorem poincare_centered_contDiff_lipschitz (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    (∫ x, (f x - ∫ y, f y ∂probability d) ^ 2 ∂probability d) ≤
      ∫ x, ‖gradient f x‖ ^ 2 ∂probability d := by
  rw [← ProbabilityVariance.variance_eq_centered (lipschitz_memLp_two hL)]
  exact poincare_contDiff_lipschitz hf hL

theorem poincare_of_bounded_fderiv (hf : ContDiff ℝ 1 f)
    (hbound : ∃ C : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ C) :
    ProbabilityVariance.variance (probability d) f ≤ ∫ x, ‖gradient f x‖ ^ 2 ∂probability d := by
  obtain ⟨C, hC⟩ := hbound
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hL : LipschitzWith L f := lipschitzWith_of_nnnorm_fderiv_le
    (hf.differentiable one_ne_zero) (fun x => by
      change ‖fderiv ℝ f x‖₊ ≤ L
      exact_mod_cast (hC x).trans (le_max_left C 0))
  exact poincare_contDiff_lipschitz hf hL

theorem poincare_smooth (hf : ContDiff ℝ 2 f)
    (hbound : ∃ C : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ C) :
    ProbabilityVariance.variance (probability d) f ≤ ∫ x, ‖gradient f x‖ ^ 2 ∂probability d :=
  poincare_of_bounded_fderiv (hf.of_le (by norm_num)) hbound

end HotSpots.StandardGaussian
