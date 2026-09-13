import HotSpots.Foundations.ScalarGaussianAffine

/-! Gaussian integration by parts converts the scale derivative into a second spatial derivative. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal
namespace HotSpots.ScalarGaussian

theorem average_spatial_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {C D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (a b x : ℝ) :
    HasDerivAt (fun z => average f (a * z) b) (a * average (deriv f) (a * x) b) x := by
  have hh := average_curve_hasDerivAt hf hD hb hd
    ((hasDerivAt_id x).const_mul a) (hasDerivAt_const x b)
  simp only [id_eq, mul_one, zero_mul, add_zero, integral_mul_const] at hh
  simpa only [average, mul_comm] using hh

theorem affine_derivative {f : ℝ → ℝ} (hf : Differentiable ℝ f) (m s r : ℝ) :
    deriv (fun z => f (m + s * z)) r = s * deriv f (m + s * r) := by
  have hh := (hf (m + s * r)).hasDerivAt.comp r
    (((hasDerivAt_id r).const_mul s).const_add m)
  simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using hh.deriv

theorem average_affine_by_parts {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hd : ∀ x, |deriv f x| ≤ D) (he : ∀ x, |deriv (deriv f) x| ≤ E) (m s : ℝ) :
    (∫ r, r * deriv f (m + s * r) ∂probability) =
      s * average (deriv (deriv f)) m s := by
  have hfd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  let g := fun r => deriv f (m + s * r)
  have hg : ContDiff ℝ 1 g := hfd.comp (by fun_prop)
  have hg' (r : ℝ) : deriv g r = s * deriv (deriv f) (m + s * r) :=
    affine_derivative (hfd.differentiable one_ne_zero) m s r
  have hgb (r : ℝ) : |deriv g r| ≤ |s| * E := by
    rw [hg', abs_mul]
    exact mul_le_mul_of_nonneg_left (he _) (abs_nonneg _)
  have hh := integration_by_parts hg hD (mul_nonneg (abs_nonneg s) hE) (fun r => hd _) hgb
  calc
    _ = ∫ r, deriv g r ∂probability := hh
    _ = ∫ r, s * deriv (deriv f) (m + s * r) ∂probability :=
      integral_congr_ae (Eventually.of_forall hg')
    _ = _ := integral_const_mul _ _

theorem weighted_derivative_integrable {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ x, |deriv f x| ≤ D) (m s : ℝ) :
    Integrable (fun r => r * deriv f (m + s * r)) probability := by
  apply (first_moment_bound_integrable D).mono' (by
    exact (continuous_id.mul ((hf.continuous_deriv le_rfl).comp (by fun_prop))).aestronglyMeasurable)
  refine Eventually.of_forall fun r => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |r| * |deriv f (m + s * r)| ≤ |r| * D := mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _)
    _ ≤ D * (1 + |r|) := by nlinarith

theorem average_curve_second_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (he : ∀ x, |deriv (deriv f) x| ≤ E)
    {m s : ℝ → ℝ} {t m' s' : ℝ} (hm : HasDerivAt m m' t) (hs : HasDerivAt s s' t) :
    HasDerivAt (fun u => average f (m u) (s u))
      (m' * average (deriv f) (m t) (s t) +
        s' * s t * average (deriv (deriv f)) (m t) (s t)) t := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hh := average_curve_hasDerivAt hf₁ hD hb hd hm hs
  have hi₁ := bounded_integrable (hf₁.continuous_deriv le_rfl) hd (m t) (s t)
  have hi₂ := weighted_derivative_integrable hf₁ hD hd (m t) (s t)
  have heq : (∫ r, deriv f (m t + s t * r) * (m' + s' * r) ∂probability) =
      m' * average (deriv f) (m t) (s t) +
        s' * s t * average (deriv (deriv f)) (m t) (s t) := by
    calc
      _ = ∫ r, m' * deriv f (m t + s t * r) + s' * (r * deriv f (m t + s t * r)) ∂probability :=
        integral_congr_ae (Eventually.of_forall fun r => by ring)
      _ = _ := by
        rw [integral_add (hi₁.const_mul m') (hi₂.const_mul s'), integral_const_mul,
          integral_const_mul, average_affine_by_parts hf hD hE hd he]
        simp only [average, mul_assoc]
  exact heq ▸ hh

end HotSpots.ScalarGaussian
