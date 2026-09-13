import HotSpots.Foundations.GaussianIntegrationByParts
import HotSpots.Foundations.ProductGaussian
import HotSpots.Foundations.EmpiricalDerivatives
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Scalar Gaussian expectations and integration by parts with all integrability discharged. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal
namespace HotSpots.ScalarGaussian

abbrev probability : Measure ℝ := gaussianReal 0 1

theorem coordinate_law :
    (StandardGaussian.probability 1).map (fun z : Space 1 => z 0) = probability := by
  rw [StandardGaussian.probability, ← map_pi_eq_stdGaussian]
  exact ProductGaussian.coordinate_law 1 1 0

theorem integral_coordinate {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z : Space 1, f (z 0) ∂StandardGaussian.probability 1) = ∫ r, f r ∂probability := by
  rw [← coordinate_law]
  exact (integral_map (ProductGaussian.coordinate_measurable 1 0).aemeasurable
    hf.aestronglyMeasurable).symm

theorem integration_by_parts {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ x, |g x| ≤ C) (hd : ∀ x, |deriv g x| ≤ D) :
    (∫ r, r * g r ∂probability) = ∫ r, deriv g r ∂probability := by
  let H : Space 1 → ℝ := fun z => g (z 0)
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have hH : ContDiff ℝ 1 H := hg.comp (Empirical.coordinate 0).contDiff
  have he (z : Space 1) : fderiv ℝ H z e = deriv g (z 0) := by
    have hh : HasFDerivAt H (deriv g (z 0) • Empirical.coordinate 0) z := by
      simpa only [Function.comp_def, Empirical.coordinate_apply] using
        ((hg.differentiable one_ne_zero) (z 0)).hasDerivAt.comp_hasFDerivAt z
          (Empirical.coordinate 0).hasFDerivAt
    rw [hh.fderiv]
    simp [e, Empirical.coordinate_apply]
  have hP : StandardGaussian.HasPolynomialGrowth H :=
    ⟨C, hC, 0, fun z => by simpa [H, Real.norm_eq_abs] using hb (z 0)⟩
  have hDP : StandardGaussian.HasPolynomialGrowth (fun z => fderiv ℝ H z e) :=
    ⟨D, hD, 0, fun z => by simpa [he z, Real.norm_eq_abs] using hd (z 0)⟩
  have hi := StandardGaussian.coordinate_integration_by_parts hH 0 hP hDP
  have hi' := hi.trans (integral_congr_ae (Eventually.of_forall he))
  change (∫ z : Space 1, z 0 * g (z 0) ∂StandardGaussian.probability 1) = _ at hi'
  exact (integral_coordinate (continuous_id.mul hg.continuous)).symm.trans
    (hi'.trans (integral_coordinate (hg.continuous_deriv le_rfl)))

def average (f : ℝ → ℝ) (m s : ℝ) : ℝ :=
  ∫ r, f (m + s * r) ∂probability

theorem bounded_integrable {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (m s : ℝ) :
    Integrable (fun r => f (m + s * r)) probability := by
  apply (integrable_const C).mono' (by fun_prop)
  exact Eventually.of_forall fun r => by simpa only [Real.norm_eq_abs] using hb (m + s * r)

theorem average_bound {f : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) (m s : ℝ) :
    |average f m s| ≤ C := by
  have hh := norm_integral_le_of_norm_le_const (μ := probability)
    (f := fun r => f (m + s * r)) (C := C)
    (Eventually.of_forall fun r => (show ‖f (m + s * r)‖ ≤ C from hb (m + s * r)))
  simpa only [average, Real.norm_eq_abs, probReal_univ, mul_one] using hh

theorem average_continuous {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) : Continuous (fun q : ℝ × ℝ => average f q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply continuousAt_of_dominated (bound := fun _ : ℝ => C)
  · exact Eventually.of_forall fun p => (hf.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun p => Eventually.of_forall fun r => hb (p.1 + p.2 * r)
  · exact integrable_const C
  · exact Eventually.of_forall fun r => (hf.comp (by fun_prop)).continuousAt

@[simp] theorem average_zero (f : ℝ → ℝ) (m : ℝ) : average f m 0 = f m := by
  simp [average]

end HotSpots.ScalarGaussian
