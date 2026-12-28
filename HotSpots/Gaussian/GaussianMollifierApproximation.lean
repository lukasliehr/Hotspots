import HotSpots.Gaussian.GaussianPoincareSmooth
import HotSpots.Gaussian.GaussianPolar
import HotSpots.Sobolev.Approximation.LipschitzMollification

/-! Smooth Lipschitz approximation, including almost-everywhere convergence of gradients. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology ContDiff NNReal Convolution

namespace HotSpots.StandardGaussian

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

def approximationKernel (d n : ℕ) : Mollification.ProbabilityKernel d :=
  Mollification.ProbabilityKernel.ofBump (Mollification.bump d n)

def approximation (f : Space d → ℝ) (n : ℕ) : Space d → ℝ :=
  LipschitzAnalysis.regularize (approximationKernel d n) f

theorem approximationKernel_contDiff (d n : ℕ) : ContDiff ℝ ∞ (approximationKernel d n) :=
  (Mollification.bump d n).contDiff_normed

theorem approximationKernel_compactSupport (d n : ℕ) : HasCompactSupport (approximationKernel d n) :=
  (Mollification.bump d n).hasCompactSupport_normed

theorem approximationKernel_support (d n : ℕ) :
    tsupport (approximationKernel d n) ⊆ closedBall (0 : Space d) ((1 / 2 : ℝ) ^ n) := by
  rw [approximationKernel, Mollification.ProbabilityKernel.ofBump_tsupport]
  exact Subset.rfl

theorem approximation_contDiff (hL : LipschitzWith L f) (n : ℕ) :
    ContDiff ℝ ∞ (approximation f n) :=
  LipschitzAnalysis.regularize_contDiff hL (approximationKernel_contDiff d n)
    (approximationKernel_compactSupport d n)

theorem approximation_gradient_bound (hL : LipschitzWith L f) (n : ℕ) (x : Space d) :
    ‖gradient (approximation f n) x‖ ≤ (L : ℝ) :=
  LipschitzAnalysis.norm_regularize_gradient_le (approximationKernel d n) hL
    (approximationKernel_contDiff d n) (approximationKernel_compactSupport d n) x

theorem approximation_lipschitz (hL : LipschitzWith L f) (n : ℕ) :
    LipschitzWith L (approximation f n) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((approximation_contDiff hL n).differentiable (by simp))
  intro x
  have hh := approximation_gradient_bound hL n x
  rw [gradient, (InnerProductSpace.toDual ℝ (Space d)).symm.norm_map] at hh
  exact_mod_cast hh

theorem approximation_error (hL : LipschitzWith L f) (n : ℕ) (x : Space d) :
    ‖approximation f n x - f x‖ ≤ (L : ℝ) * (1 / 2 : ℝ) ^ n :=
  LipschitzAnalysis.regularize_error (approximationKernel d n)
    (approximationKernel_contDiff d n).continuous hL (approximationKernel_support d n) x

theorem approximation_tendsto (hL : LipschitzWith L f) (x : Space d) :
    Tendsto (fun n => approximation f n x) atTop (𝓝 (f x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => approximation_error hL n x)
  have hr : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    Mollification.bump_rOut_tendsto d
  simpa only [mul_zero] using (tendsto_const_nhds (x := (L : ℝ))).mul hr

theorem approximation_bound (hL : LipschitzWith L f) (n : ℕ) (x : Space d) :
    ‖approximation f n x‖ ≤ ‖f x‖ + (L : ℝ) := by
  calc
    ‖approximation f n x‖ ≤ ‖approximation f n x - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
    _ ≤ (L : ℝ) * (1 / 2 : ℝ) ^ n + ‖f x‖ := by gcongr; exact approximation_error hL n x
    _ ≤ ‖f x‖ + (L : ℝ) := by
      have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [L.coe_nonneg]

theorem approximation_gradient_convolution (hL : LipschitzWith L f) (n : ℕ) (x : Space d) :
    gradient (approximation f n) x =
      ((Mollification.bump d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient f) x := by
  rw [approximation, LipschitzAnalysis.regularize_gradient hL
    (approximationKernel_contDiff d n) (approximationKernel_compactSupport d n), convolution_def]
  rfl

theorem ae_approximation_gradient_tendsto_volume (hL : LipschitzWith L f) :
    ∀ᵐ x ∂volume, Tendsto (fun n => gradient (approximation f n) x) atTop (𝓝 (gradient f x)) := by
  have hb : ∀ᶠ n in atTop, (Mollification.bump d n).rOut ≤ 2 * (Mollification.bump d n).rIn :=
    Eventually.of_forall fun n => by
      change (1 / 2 : ℝ) ^ n ≤ 2 * ((1 / 2 : ℝ) ^ n / 2)
      linarith
  have hh := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (Mollification.bump_rOut_tendsto d) hb (LipschitzAnalysis.gradient_locallyIntegrable hL)
  filter_upwards [hh] with x hx
  simpa only [approximation_gradient_convolution hL] using hx

theorem probability_absolutelyContinuous (d : ℕ) : probability d ≪ volume := by
  rw [probability_eq_withDensity]
  exact withDensity_absolutelyContinuous volume _

theorem ae_approximation_gradient_tendsto (hL : LipschitzWith L f) :
    ∀ᵐ x ∂probability d, Tendsto (fun n => gradient (approximation f n) x) atTop (𝓝 (gradient f x)) :=
  (ae_approximation_gradient_tendsto_volume hL).filter_mono (probability_absolutelyContinuous d).ae_le

end HotSpots.StandardGaussian
