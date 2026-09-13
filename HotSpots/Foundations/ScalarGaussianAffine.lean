import HotSpots.Foundations.ScalarGaussianCalculus

/-! Differentiation of the scalar Gaussian expectation in its mean and scale. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal
namespace HotSpots.ScalarGaussian

def sampleLinear (r : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem sampleLinear_apply (r : ℝ) (v : ℝ × ℝ) :
    sampleLinear r v = v.1 + r * v.2 := rfl

theorem sampleLinear_norm (r : ℝ) : ‖sampleLinear r‖ ≤ 1 + |r| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change |v.1 + r * v.2| ≤ _
  calc
    _ ≤ |v.1| + |r| * |v.2| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ ‖v‖ + |r| * ‖v‖ := add_le_add (norm_fst_le v)
      (mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _))
    _ = (1 + |r|) * ‖v‖ := by ring

def sampleDerivative (f : ℝ → ℝ) (q : ℝ × ℝ) (r : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  deriv f (q.1 + q.2 * r) • sampleLinear r

theorem sampleDerivative_bound {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x, |deriv f x| ≤ D) (q : ℝ × ℝ) (r : ℝ) :
    ‖sampleDerivative f q r‖ ≤ D * (1 + |r|) := by
  rw [sampleDerivative, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hb _) (sampleLinear_norm r) (norm_nonneg _) hD

theorem first_moment_bound_integrable (D : ℝ) :
    Integrable (fun r : ℝ => D * (1 + |r|)) probability := by
  have hi : Integrable (fun r : ℝ => r) probability := IsGaussian.integrable_id
  simpa only [Real.norm_eq_abs, Pi.add_apply] using ((integrable_const (1 : ℝ)).add hi.norm).const_mul D

theorem sampleDerivative_continuous {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (q : ℝ × ℝ) :
    Continuous (sampleDerivative f q) := by
  unfold sampleDerivative sampleLinear
  exact ((hf.continuous_deriv le_rfl).comp (by fun_prop)).smul (by fun_prop)

theorem sampleDerivative_integrable {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, |deriv f x| ≤ D) (q : ℝ × ℝ) :
    Integrable (sampleDerivative f q) probability :=
  (first_moment_bound_integrable D).mono' (sampleDerivative_continuous hf q).aestronglyMeasurable
    (Eventually.of_forall fun r => sampleDerivative_bound hD hb q r)

theorem average_hasFDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {C D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => average f p.1 p.2)
      (∫ r, sampleDerivative f q r ∂probability) q := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (bound := fun r : ℝ => D * (1 + |r|)) univ_mem
  · exact Eventually.of_forall fun p => (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact bounded_integrable hf.continuous hb q.1 q.2
  · exact (sampleDerivative_continuous hf q).aestronglyMeasurable
  · exact Eventually.of_forall fun r p _ => sampleDerivative_bound hD hd p r
  · exact first_moment_bound_integrable D
  · refine Eventually.of_forall fun r p _ => ?_
    have hh := ((hf.differentiable one_ne_zero) (sampleLinear r p)).hasDerivAt.comp_hasFDerivAt p
      (sampleLinear r).hasFDerivAt
    simpa only [Function.comp_def, sampleLinear_apply, sampleDerivative, mul_comm] using hh

theorem average_curve_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {C D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    {m s : ℝ → ℝ} {t m' s' : ℝ} (hm : HasDerivAt m m' t) (hs : HasDerivAt s s' t) :
    HasDerivAt (fun u => average f (m u) (s u))
      (∫ r, deriv f (m t + s t * r) * (m' + s' * r) ∂probability) t := by
  have hh := (average_hasFDerivAt hf hD hb hd (m t, s t)).comp_hasDerivAt t (hm.prodMk hs)
  rw [ContinuousLinearMap.integral_apply (sampleDerivative_integrable hf hD hd (m t, s t))] at hh
  simpa only [Function.comp_def, sampleDerivative, ContinuousLinearMap.smul_apply,
    smul_eq_mul, sampleLinear_apply, mul_comm] using hh

end HotSpots.ScalarGaussian
