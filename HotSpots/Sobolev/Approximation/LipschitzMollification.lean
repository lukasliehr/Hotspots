import HotSpots.Sobolev.Approximation.LipschitzWeakGradient
import HotSpots.Sobolev.Approximation.ProbabilityKernel

/-! Smooth convolution and its exact gradient for global Lipschitz functions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Convolution NNReal

namespace HotSpots.LipschitzAnalysis

variable {d : ℕ} {L : ℝ≥0} {f ρ : Space d → ℝ}

def regularize (ρ f : Space d → ℝ) : Space d → ℝ :=
  f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ

theorem regularize_integral (ρ f : Space d → ℝ) (x : Space d) :
    regularize ρ f x = ∫ h, ρ h * f (x - h) := by
  rw [regularize, convolution_eq_swap]
  apply integral_congr_ae
  exact Eventually.of_forall fun h => mul_comm _ _

theorem regularize_contDiff (hf : LipschitzWith L f)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    ContDiff ℝ ∞ (regularize ρ f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (show LocallyIntegrable f volume from hf.continuous.locallyIntegrable) hρ

theorem gradient_locallyIntegrable (hf : LipschitzWith L f) :
    LocallyIntegrable (gradient f) volume :=
  (memLp_top_of_bound (measurable_gradient f).aestronglyMeasurable (L : ℝ)
    (Eventually.of_forall (norm_gradient_le hf))).locallyIntegrable le_top

theorem regularize_fderiv (hf : LipschitzWith L f)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (x v : Space d) :
    fderiv ℝ (regularize ρ f) x v = ∫ y, fderiv ℝ f y v * ρ (x - y) := by
  have hfL : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hfL hρ1 x
  have ht : ContDiff ℝ 1 (fun y => ρ (x - y)) :=
    hρ1.comp (contDiff_const.sub contDiff_id)
  have htc : HasCompactSupport (fun y => ρ (x - y)) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  have hi := integral_mul_fderiv hf ht htc v
  simp only [Mollification.translated_kernel_fderiv hρ, mul_neg, integral_neg] at hi
  change fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ) x v = _
  rw [hd.fderiv, convolution_precompR_apply _ hfL (hc.fderiv ℝ)
    (hρ1.continuous_fderiv one_ne_zero), convolution_def]
  exact neg_injective hi

theorem regularize_gradient (hf : LipschitzWith L f)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (x : Space d) :
    gradient (regularize ρ f) x = ∫ h, ρ h • gradient f (x - h) := by
  have hconv := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hρ.continuous (gradient_locallyIntegrable hf) x
  have hi : Integrable (fun y => ρ (x - y) • gradient f y) volume := hconv.integrable_swap
  have he : gradient (regularize ρ f) x =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient f) x := by
    apply ext_inner_right ℝ
    intro v
    calc
      inner ℝ (gradient (regularize ρ f) x) v =
          ∫ y, fderiv ℝ f y v * ρ (x - y) := by
        rw [inner_gradient_left, regularize_fderiv hf hρ hc]
      _ = ∫ y, inner ℝ v (ρ (x - y) • gradient f y) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change fderiv ℝ f y v * ρ (x - y) = inner ℝ v (ρ (x - y) • gradient f y)
          rw [real_inner_smul_right, real_inner_comm (gradient f y) v, inner_gradient_left, mul_comm]
      _ = inner ℝ v ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient f) x) := by
        rw [convolution_eq_swap]
        exact (innerSL ℝ v).integral_comp_comm hi
      _ = _ := real_inner_comm _ _
  rw [he, convolution_def]
  rfl

theorem regularize_error (k : Mollification.ProbabilityKernel d)
    (hk : Continuous k) (hf : LipschitzWith L f) {δ : ℝ}
    (hs : tsupport k ⊆ closedBall (0 : Space d) δ) (x : Space d) :
    ‖regularize k f x - f x‖ ≤ (L : ℝ) * δ := by
  have hc : HasCompactSupport k := (isCompact_closedBall (0 : Space d) δ).of_isClosed_subset
    isClosed_closure hs
  have hi : Integrable (fun h => k h * f (x - h)) volume :=
    (show Continuous (fun h => k h * f (x - h)) from
      hk.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hc.mul_right
  have he : regularize k f x - f x = ∫ h, k h * (f (x - h) - f x) := by
    calc
      _ = (∫ h, k h * f (x - h)) - ∫ h, k h * f x := by
        rw [regularize_integral, integral_mul_const, k.integral_one, one_mul]
      _ = _ := by
        rw [← integral_sub hi (k.integrable.mul_const _)]
        apply integral_congr_ae
        exact Eventually.of_forall fun h => (mul_sub _ _ _).symm
  rw [he]
  calc
    ‖∫ h, k h * (f (x - h) - f x)‖ ≤ ∫ h, k h * ((L : ℝ) * δ) := by
      apply norm_integral_le_of_norm_le (k.integrable.mul_const _)
      apply Eventually.of_forall
      intro h
      by_cases hh : h ∈ tsupport k
      · have hb : ‖h‖ ≤ δ := by simpa using hs hh
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (k.nonneg h)]
        apply mul_le_mul_of_nonneg_left _ (k.nonneg h)
        calc
          ‖f (x - h) - f x‖ ≤ (L : ℝ) * ‖(x - h) - x‖ := hf.norm_sub_le _ _
          _ = (L : ℝ) * ‖h‖ := by rw [sub_sub_cancel_left, norm_neg]
          _ ≤ _ := mul_le_mul_of_nonneg_left hb L.coe_nonneg
      · rw [image_eq_zero_of_notMem_tsupport hh]
        simp
    _ = _ := by rw [integral_mul_const, k.integral_one, one_mul]

theorem norm_regularize_gradient_le (k : Mollification.ProbabilityKernel d)
    (hf : LipschitzWith L f) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (x : Space d) : ‖gradient (regularize k f) x‖ ≤ (L : ℝ) := by
  rw [regularize_gradient hf hk hc, ← k.integral_measure (fun h => gradient f (x - h))]
  have h := norm_integral_le_of_norm_le_const (μ := k.measure)
    (Eventually.of_forall fun h => norm_gradient_le hf (x - h))
  simpa using h

end HotSpots.LipschitzAnalysis
