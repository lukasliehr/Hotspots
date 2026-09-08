import HotSpots.Foundations.GaussianCovarianceIntegrability

/-! The exact derivative-integral identity in a rotating Gaussian frame.
Only C1 regularity and a bounded first derivative are needed.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.StandardGaussian

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem movingDerivative_continuous (hf : ContDiff ℝ 1 f) (t : ℝ) :
    Continuous (movingDerivative f t) := by
  have hm : Continuous (fun z : Space d × Space d => Real.cos t • z.1 + (-Real.sin t) • z.2) := by
    fun_prop
  exact (continuous_snd.inner ((continuous_gradient hf).comp continuous_fst)).mul
    (hf.continuous.comp hm)

theorem movingGradientPair_continuous (hf : ContDiff ℝ 1 f) (t : ℝ) :
    Continuous (movingGradientPair f t) := by
  have hm : Continuous (fun z : Space d × Space d => Real.cos t • z.1 + (-Real.sin t) • z.2) := by
    fun_prop
  exact ((hf.continuous_fderiv one_ne_zero).comp hm).clm_apply
    ((continuous_gradient hf).comp continuous_fst)

theorem movingDerivative_bound (hL : LipschitzWith L f) (t : ℝ) (z : Space d × Space d) :
    ‖movingDerivative f t z‖ ≤
      ((L : ℝ) * (‖f 0‖ + (L : ℝ))) * (1 + (‖z.1‖ + ‖z.2‖)) ^ 2 := by
  have hm : ‖Real.cos t • z.1 + (-Real.sin t) • z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := by
    simpa only [rotatedFirst, Real.cos_neg, Real.sin_neg] using norm_rotatedFirst_le (-t) z
  have h₂ := lipschitz_growth_of_norm_le hL hm
  have h₁ : ‖inner ℝ z.2 (gradient f z.1)‖ ≤ (L : ℝ) * (1 + (‖z.1‖ + ‖z.2‖)) := by
    apply (norm_inner_le_norm _ _).trans
    calc
      ‖z.2‖ * ‖gradient f z.1‖ ≤ (1 + (‖z.1‖ + ‖z.2‖)) * (L : ℝ) := by
        gcongr
        · linarith [norm_nonneg z.1]
        · exact LipschitzAnalysis.norm_gradient_le hL _
      _ = _ := mul_comm _ _
  rw [movingDerivative, norm_mul]
  calc
    _ ≤ ((L : ℝ) * (1 + (‖z.1‖ + ‖z.2‖))) *
        ((‖f 0‖ + (L : ℝ)) * (1 + (‖z.1‖ + ‖z.2‖))) := by gcongr
    _ = _ := by ring

theorem movingDerivative_integrable (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) (t : ℝ) :
    Integrable (movingDerivative f t) ((probability d).prod (probability d)) :=
  product_polynomial_bound_integrable (movingDerivative_continuous hf t).aestronglyMeasurable
    (movingDerivative_bound hL t)

theorem movingGradientPair_bound (hL : LipschitzWith L f) (t : ℝ) (z : Space d × Space d) :
    ‖movingGradientPair f t z‖ ≤ (L : ℝ) ^ 2 := by
  apply (lipschitz_fderiv_bound hL _ _).trans
  calc
    (L : ℝ) * ‖gradient f z.1‖ ≤ (L : ℝ) * (L : ℝ) := by
      gcongr
      exact LipschitzAnalysis.norm_gradient_le hL _
    _ = _ := by ring

theorem movingGradientPair_integrable (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) (t : ℝ) :
    Integrable (movingGradientPair f t) ((probability d).prod (probability d)) :=
  Integrable.of_bound (movingGradientPair_continuous hf t).aestronglyMeasurable ((L : ℝ) ^ 2)
    (Eventually.of_forall (movingGradientPair_bound hL t))

theorem movingDerivative_rotation (t : ℝ) (z : Space d × Space d) :
    movingDerivative f t (ContinuousLinearMap.rotation t z) = covarianceDerivative f t z := by
  change inner ℝ (rotatedVelocity d t z) (gradient f (rotatedFirst d t z)) *
    f (Real.cos t • rotatedFirst d t z + (-Real.sin t) • rotatedVelocity d t z) = _
  rw [movingFrame_inverse, real_inner_comm, inner_gradient_left]
  exact mul_comm _ _

theorem movingGradientPair_rotation (t : ℝ) (z : Space d × Space d) :
    movingGradientPair f t (ContinuousLinearMap.rotation t z) = gradientPair f t z := by
  change fderiv ℝ f (Real.cos t • rotatedFirst d t z + (-Real.sin t) • rotatedVelocity d t z)
    (gradient f (rotatedFirst d t z)) = _
  rw [movingFrame_inverse, ← inner_gradient_left]
  rfl

theorem moving_integral_by_parts (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) (t : ℝ) :
    (∫ z, movingDerivative f t z ∂(probability d).prod (probability d)) =
      (-Real.sin t) * ∫ z, movingGradientPair f t z ∂(probability d).prod (probability d) := by
  calc
    _ = ∫ x, ∫ y, movingDerivative f t (x, y) ∂probability d ∂probability d :=
      integral_prod _ (movingDerivative_integrable hf hL t)
    _ = ∫ x, (-Real.sin t) * ∫ y, movingGradientPair f t (x, y) ∂probability d ∂probability d := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => affine_integration_by_parts hf hL
        (Real.cos t) (-Real.sin t) x (gradient f x)
    _ = _ := by
      rw [integral_const_mul, integral_prod _ (movingGradientPair_integrable hf hL t)]

theorem covarianceDerivative_integral (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) (t : ℝ) :
    (∫ z, covarianceDerivative f t z ∂(probability d).prod (probability d)) =
      (-Real.sin t) * ∫ z, gradientPair f t z ∂(probability d).prod (probability d) := by
  have hd := rotation_integral d t (movingDerivative_continuous hf t).aestronglyMeasurable
  have hg := rotation_integral d t (movingGradientPair_continuous hf t).aestronglyMeasurable
  simp only [movingDerivative_rotation] at hd
  simp only [movingGradientPair_rotation] at hg
  rw [hd, moving_integral_by_parts hf hL t, ← hg]

end HotSpots.StandardGaussian
