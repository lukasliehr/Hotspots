import HotSpots.Core.SpectralGap.GaussianBallIntegration

/-! Differentiate the actual radial average under a uniform integrable bound.
The input is C1 and globally Lipschitz; compact smooth approximants satisfy these hypotheses. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.GaussianBall

variable {n : ℕ} {f : Space n → ℝ} {L : ℝ≥0}

def radialAverage (n : ℕ) {R : ℝ} (hR : 0 < R) (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ r, f (r • x) ∂ RadialGaussian.probability n hR

theorem radial_sample_hasFDerivAt (hf : Differentiable ℝ f) (r : ℝ) (x : Space n) :
    HasFDerivAt (fun x => f (r • x)) (r • fderiv ℝ f (r • x)) x := by
  have hh := (hf (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have he : (fderiv ℝ f (r • x)).comp (r • ContinuousLinearMap.id ℝ (Space n)) =
      r • fderiv ℝ f (r • x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [he] at hh
  exact hh

theorem radial_derivative_continuous (hf : ContDiff ℝ 1 f) (x : Space n) :
    Continuous (fun r : ℝ => r • fderiv ℝ f (r • x)) :=
  continuous_id.smul ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop))

theorem radial_derivative_bound {R : ℝ} (hR : 0 < R) (hL : LipschitzWith L f) :
    ∀ᵐ r ∂ RadialGaussian.probability n hR, ∀ x : Space n,
      ‖r • fderiv ℝ f (r • x)‖ ≤ R * (L : ℝ) := by
  filter_upwards [RadialGaussian.ae_mem_interval n hR] with r hr
  intro x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
  calc
    r * ‖fderiv ℝ f (r • x)‖ ≤ r * (L : ℝ) :=
      mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hL) hr.1.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hr.2.le L.coe_nonneg

theorem radialAverage_hasFDerivAt {R : ℝ} (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hL : LipschitzWith L f) (x : Space n) :
    HasFDerivAt (radialAverage n hR f)
      (∫ r, r • fderiv ℝ f (r • x) ∂ RadialGaussian.probability n hR) x := by
  have hfc (x : Space n) : Continuous (fun r : ℝ => f (r • x)) := hf.continuous.comp (by fun_prop)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x r => f (r • x)) (F' := fun x r => r • fderiv ℝ f (r • x))
    (s := univ) (bound := fun _ => R * (L : ℝ)) univ_mem
    (Eventually.of_forall fun x => (hfc x).aestronglyMeasurable)
    ((RadialGaussian.continuousOn_memLp n hR (hfc x).continuousOn 1).integrable (by norm_num))
    (radial_derivative_continuous hf x).aestronglyMeasurable
    ((radial_derivative_bound hR hL).mono fun _ hr x _ => hr x) (integrable_const _)
  exact Eventually.of_forall fun r x _ => radial_sample_hasFDerivAt (hf.differentiable one_ne_zero) r x

theorem radialAverage_fderiv_bound {R : ℝ} (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hL : LipschitzWith L f) (x : Space n) :
    ‖fderiv ℝ (radialAverage n hR f) x‖ ≤ R * (L : ℝ) := by
  rw [(radialAverage_hasFDerivAt hR hf hL x).fderiv]
  have hh := norm_integral_le_of_norm_le_const
    ((radial_derivative_bound hR hL).mono fun _ hr => hr x)
  simpa using hh

theorem radialAverage_lipschitz {R : ℝ} (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hL : LipschitzWith L f) :
    LipschitzWith (⟨R, hR.le⟩ * L) (radialAverage n hR f) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    (fun x => (radialAverage_hasFDerivAt hR hf hL x).differentiableAt)
  intro x
  exact_mod_cast radialAverage_fderiv_bound hR hf hL x

theorem radial_gradient_integrable {R : ℝ} (hR : 0 < R) (hf : ContDiff ℝ 1 f) (x : Space n) :
    Integrable (fun r : ℝ => r • gradient f (r • x)) (RadialGaussian.probability n hR) := by
  have hc : Continuous (fun r : ℝ => r • gradient f (r • x)) :=
    continuous_id.smul ((continuous_gradient hf).comp (by fun_prop))
  exact (RadialGaussian.continuousOn_memLp n hR hc.continuousOn 1).integrable (by norm_num)

theorem radialAverage_gradient {R : ℝ} (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hL : LipschitzWith L f) (x : Space n) :
    gradient (radialAverage n hR f) x = ∫ r, r • gradient f (r • x) ∂ RadialGaussian.probability n hR := by
  have hi := (RadialGaussian.continuousOn_memLp n hR (radial_derivative_continuous hf x).continuousOn 1).integrable
    (by norm_num : (1 : ENNReal) ≤ 1)
  have hg := radial_gradient_integrable hR hf x
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, (radialAverage_hasFDerivAt hR hf hL x).fderiv,
    ContinuousLinearMap.integral_apply hi v]
  calc
    _ = ∫ r, inner ℝ v (r • gradient f (r • x)) ∂ RadialGaussian.probability n hR := by
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by
        change (r • fderiv ℝ f (r • x)) v = inner ℝ v (r • gradient f (r • x))
        rw [smul_apply, smul_eq_mul, real_inner_smul_right, real_inner_comm _ v, inner_gradient_left]
    _ = inner ℝ v (∫ r, r • gradient f (r • x) ∂ RadialGaussian.probability n hR) := integral_inner hg v
    _ = _ := real_inner_comm _ _

theorem radialAverage_tangentialGradient {R : ℝ} (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hL : LipschitzWith L f) (u : Polar.UnitSphere n) :
    SphereAnalysis.tangentialGradient (radialAverage n hR f) u =
      ∫ r, r • SphereAnalysis.tangentProjection u (gradient f (r • (u : Space n)))
        ∂ RadialGaussian.probability n hR := by
  unfold SphereAnalysis.tangentialGradient
  rw [radialAverage_gradient hR hf hL]
  rw [← (SphereAnalysis.tangentProjection u).integral_comp_comm (radial_gradient_integrable hR hf u)]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => map_smul (SphereAnalysis.tangentProjection u) r _

end HotSpots.GaussianBall
