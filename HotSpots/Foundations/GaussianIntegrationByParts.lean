import HotSpots.Foundations.GaussianDensityDerivative

/-!
# Gaussian integration by parts

The ambient integration-by-parts theorem is applied to the actual Gaussian
density. Polynomial growth supplies every required absolute integrability
condition, so no compact-support hypothesis or boundary term is assumed.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.StandardGaussian

variable {d : ℕ} {H : Space d → ℝ}

def HasPolynomialGrowth (H : Space d → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x, ‖H x‖ ≤ C * (1 + ‖x‖) ^ N

theorem HasPolynomialGrowth.integrable (h : HasPolynomialGrowth H)
    (hm : AEStronglyMeasurable H (probability d)) : Integrable H (probability d) := by
  obtain ⟨C, _, N, hb⟩ := h
  exact polynomial_bound_integrable hm hb

theorem HasPolynomialGrowth.inner_mul (h : HasPolynomialGrowth H) (v : Space d) :
    HasPolynomialGrowth (fun x => inner ℝ x v * H x) := by
  obtain ⟨C, hC, N, hb⟩ := h
  refine ⟨C * ‖v‖, mul_nonneg hC (norm_nonneg _), N + 1, ?_⟩
  intro x
  change ‖inner ℝ x v * H x‖ ≤ _
  rw [norm_mul]
  calc
    ‖inner ℝ x v‖ * ‖H x‖ ≤ (‖x‖ * ‖v‖) * (C * (1 + ‖x‖) ^ N) := by
      gcongr
      · exact norm_inner_le_norm _ _
      · exact hb x
    _ ≤ ((1 + ‖x‖) * ‖v‖) * (C * (1 + ‖x‖) ^ N) := by
      gcongr
      linarith
    _ = C * ‖v‖ * (1 + ‖x‖) ^ (N + 1) := by rw [pow_succ]; ring

theorem integration_by_parts_of_integrable (hH : Differentiable ℝ H) (v : Space d)
    (hI : Integrable H (probability d))
    (hD : Integrable (fun x => fderiv ℝ H x v) (probability d))
    (hX : Integrable (fun x => inner ℝ x v * H x) (probability d)) :
    (∫ x, inner ℝ x v * H x ∂probability d) = ∫ x, fderiv ℝ H x v ∂probability d := by
  have hIw := (integrable_density_iff d H).mp hI
  have hDw := (integrable_density_iff d (fun x => fderiv ℝ H x v)).mp hD
  have hXw := (integrable_density_iff d (fun x => inner ℝ x v * H x)).mp hX
  have hfg : Integrable (fun x => H x * density d x) volume := by
    simpa only [smul_eq_mul, mul_comm] using hIw
  have hf'g : Integrable (fun x => fderiv ℝ H x v * density d x) volume := by
    simpa only [smul_eq_mul, mul_comm] using hDw
  have hfg' : Integrable (fun x => H x * fderiv ℝ (density d) x v) volume := by
    apply hXw.neg.congr
    exact Eventually.of_forall fun x => by
      change -(density d x * (inner ℝ x v * H x)) = H x * fderiv ℝ (density d) x v
      rw [density_fderiv]
      ring
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun x _ => hH x) (fun x _ => (density_contDiff d).differentiable (by simp) x)
  have hl : (∫ x, H x * fderiv ℝ (density d) x v) =
      -(∫ x, inner ℝ x v * H x ∂probability d) := by
    rw [integral_density, ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change H x * fderiv ℝ (density d) x v = -(density d x * (inner ℝ x v * H x))
      rw [density_fderiv]
      ring
  have hr : (∫ x, fderiv ℝ H x v * density d x) = ∫ x, fderiv ℝ H x v ∂probability d := by
    rw [integral_density]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  rw [hl, hr] at hi
  exact neg_injective hi

/-- The integration-by-parts conclusion under exactly polynomial growth of
the function and its derivative in the direction used. -/
theorem integration_by_parts (hH : ContDiff ℝ 1 H) (v : Space d)
    (hP : HasPolynomialGrowth H)
    (hDP : HasPolynomialGrowth (fun x => fderiv ℝ H x v)) :
    (∫ x, inner ℝ x v * H x ∂probability d) = ∫ x, fderiv ℝ H x v ∂probability d := by
  apply integration_by_parts_of_integrable (hH.differentiable one_ne_zero) v
    (hP.integrable hH.continuous.aestronglyMeasurable)
  · exact hDP.integrable
      ((hH.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
  · exact (hP.inner_mul v).integrable
      ((continuous_id.inner continuous_const).mul hH.continuous).aestronglyMeasurable

theorem coordinate_integration_by_parts (hH : ContDiff ℝ 1 H) (i : Fin d)
    (hP : HasPolynomialGrowth H)
    (hDP : HasPolynomialGrowth (fun x => fderiv ℝ H x (EuclideanSpace.basisFun (Fin d) ℝ i))) :
    (∫ x, x i * H x ∂probability d) =
      ∫ x, fderiv ℝ H x (EuclideanSpace.basisFun (Fin d) ℝ i) ∂probability d := by
  simpa only [EuclideanSpace.inner_basisFun_real] using
    integration_by_parts hH (EuclideanSpace.basisFun (Fin d) ℝ i) hP hDP

end HotSpots.StandardGaussian
