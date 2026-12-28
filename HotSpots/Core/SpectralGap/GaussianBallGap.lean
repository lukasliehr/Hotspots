import HotSpots.Core.SpectralGap.GaussianBallSmoothGap
import HotSpots.Core.SpectralGap.VarianceSmoothDensity

/-! The full Gaussian ball variance inequality for the original weak H1 pairs.
The constant is independent of the radius and converges to one half. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.GaussianBall

theorem hasVarianceBound {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    ProbabilityVariance.HasVarianceBound (weight n (by omega) hR) (gapConstant n) := by
  apply ProbabilityVariance.hasVarianceBound_of_smooth _ isOpen_ball (isBounded_ball)
    (convex_ball _ _) (nonempty_ball.mpr hR)
  intro f hf hc
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨L, hL⟩ := compact_contDiff_lipschitz hf₁ hc
  exact poincare_contDiff_lipschitz hn hR hf₁ hL

theorem poincare {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : Space n → ℝ} {G : Space n → Space n} (hf : HasH1Gradient (ball (0 : Space n) R) f G) :
    ProbabilityVariance.variance (probability n (by omega) hR) f ≤
      ((n : ℝ) / (2 * ((n : ℝ) - 1))) * ∫ x, ‖G x‖ ^ 2 ∂probability n (by omega) hR :=
  hasVarianceBound hn hR f G hf

theorem poincare_centered {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : Space n → ℝ} {G : Space n → Space n} (hf : HasH1Gradient (ball (0 : Space n) R) f G) :
    (∫ x, (f x - ∫ y, f y ∂probability n (by omega) hR) ^ 2 ∂probability n (by omega) hR) ≤
      gapConstant n * ∫ x, ‖G x‖ ^ 2 ∂probability n (by omega) hR := by
  have hf₂ : MemLp f 2 (probability n (by omega) hR) := (weight n (by omega) hR).memLp_iff.mpr hf.1
  rw [← ProbabilityVariance.variance_eq_centered hf₂]
  exact poincare hn hR hf

theorem gapConstant_eq {n : ℕ} (hn : 2 ≤ n) :
    gapConstant n = (1 / 2 : ℝ) + (2 * ((n : ℝ) - 1))⁻¹ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold gapConstant
  field_simp
  ring

theorem gapConstant_tendsto : Tendsto gapConstant atTop (𝓝 (1 / 2 : ℝ)) := by
  have hi : Tendsto (fun n : ℕ => (2 * (n : ℝ) + (-2 : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_mul_add_inv_atTop_nhds_zero 2 (-2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hh := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hi
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [gapConstant_eq hn]
  congr 2
  ring

end HotSpots.GaussianBall
