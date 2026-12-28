import HotSpots.Core.SpectralGap.GaussianBallComponents
import HotSpots.Core.SpectralGap.VectorCauchySchwarz
import HotSpots.Core.SpectralGap.RadialGaussianGap
import HotSpots.Core.SpectralGap.RadialGaussianMoment

/-! Radial variance and the tangential energy of the actual radial average. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.GaussianBall

variable {n : ℕ} {f : Space n → ℝ} {L : ℝ≥0}

theorem ray_hasDerivAt (hf : ContDiff ℝ 1 f) (u : Polar.UnitSphere n) (r : ℝ) :
    HasDerivAt (fun r : ℝ => f (r • (u : Space n))) (radialComponent f (u, r)) r := by
  have hh := ((hf.differentiable one_ne_zero) (r • (u : Space n))).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).smul_const (u : Space n))
  have he : radialComponent f (u, r) = (fderiv ℝ f (r • (u : Space n))) u := by
    change inner ℝ (u : Space n) (gradient f (r • (u : Space n))) = _
    rw [real_inner_comm, inner_gradient_left]
  rw [he]
  simpa only [Function.comp_def, id_eq, one_smul] using hh

theorem ray_variance_gap {R : ℝ} (hR : 0 < R) (hf : ContDiff ℝ 1 f) (u : Polar.UnitSphere n) :
    ProbabilityVariance.variance (RadialGaussian.probability n hR)
      (fun r => f (r • (u : Space n))) ≤
      (1 / 2 : ℝ) * ∫ r, (radialComponent f (u, r)) ^ 2 ∂ RadialGaussian.probability n hR := by
  have hc : ContDiff ℝ 1 (fun r : ℝ => f (r • (u : Space n))) := hf.comp (by fun_prop)
  have hd : deriv (fun r : ℝ => f (r • (u : Space n))) = fun r => radialComponent f (u, r) :=
    funext fun r => (ray_hasDerivAt hf u r).deriv
  have hg : Continuous (fun r : ℝ => radialComponent f (u, r)) :=
    (radialComponent_continuous hf).comp (by fun_prop)
  have hh := RadialGaussian.radial_variance_gap n hR
    (fun ε _ => hc.contDiffOn.absolutelyContinuousOnInterval)
    (RadialGaussian.continuousOn_memLp n hR hc.continuous.continuousOn 2)
    (show MemLp (deriv (fun r : ℝ => f (r • (u : Space n)))) 2
        (RadialGaussian.probability n hR) by
      rw [hd]
      exact RadialGaussian.continuousOn_memLp n hR hg.continuousOn 2)
  simpa only [hd] using hh

theorem radialAverage_tangential_bound (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) (u : Polar.UnitSphere n) :
    ‖SphereAnalysis.tangentialGradient (radialAverage n hR f) u‖ ^ 2 ≤
      ((n : ℝ) / 2) * ∫ r, ‖tangentialComponent f (u, r)‖ ^ 2
        ∂ RadialGaussian.probability n hR := by
  rw [radialAverage_tangentialGradient hR hf hL]
  have hg : Continuous (fun r : ℝ => tangentialComponent f (u, r)) :=
    (tangentialComponent_continuous hf).comp (by fun_prop)
  have hh := FiniteMean.integral_smul_sq_le
    (RadialGaussian.continuousOn_memLp n hR continuous_id.continuousOn 2)
    (RadialGaussian.continuousOn_memLp n hR hg.continuousOn 2)
  exact hh.trans (mul_le_mul_of_nonneg_right (RadialGaussian.second_moment_le hn hR)
    (integral_nonneg fun r => sq_nonneg _))

end HotSpots.GaussianBall
