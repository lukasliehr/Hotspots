import HotSpots.Core.SpectralGap.GaussianBallRayEstimates
import HotSpots.Core.SpectralGap.ProductVariance

/-! Uniform Gaussian ball variance for C1 Lipschitz functions, with the exact constant. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.GaussianBall

def gapConstant (n : ℕ) : ℝ := (n : ℝ) / (2 * ((n : ℝ) - 1))

theorem gapConstant_ge_half {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ gapConstant n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold gapConstant
  apply (le_div_iff₀ (by linarith : 0 < 2 * ((n : ℝ) - 1))).mpr
  linarith

theorem gapConstant_factor (n : ℕ) :
    ((n : ℝ) - 1)⁻¹ * ((n : ℝ) / 2) = gapConstant n := by
  simp only [gapConstant, div_eq_mul_inv, mul_inv_rev]
  ring

variable {n : ℕ} {f : Space n → ℝ} {L : ℝ≥0}

theorem radialAverage_variance_gap (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    ProbabilityVariance.variance (Polar.sphereProbability n)
      (fun u : Polar.UnitSphere n => radialAverage n hR f u) ≤
      gapConstant n * ∫ u, ∫ r, ‖tangentialComponent f (u, r)‖ ^ 2
        ∂ RadialGaussian.probability n hR ∂Polar.sphereProbability n := by
  have hn₀ : 0 < n := by omega
  let : IsProbabilityMeasure (Polar.sphereProbability n) := Polar.sphereProbability_isProbability hn₀
  have hmL : LipschitzOnWith (⟨R, hR.le⟩ * L) (radialAverage n hR f)
      (sphere (0 : Space n) 1) := (radialAverage_lipschitz hR hf hL).lipschitzOnWith
  have hmd (u : Polar.UnitSphere n) := (radialAverage_hasFDerivAt hR hf hL (u : Space n)).differentiableAt
  have hi := SphereAnalysis.sphere_energy_integrable hn₀ hmL hmd
  have hj := (tangentialComponent_memLp_two hn₀ hR hf hL).norm.integrable_sq.integral_prod_left
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ ((n : ℝ) - 1)⁻¹ * ∫ u, ‖SphereAnalysis.tangentialGradient (radialAverage n hR f) u‖ ^ 2
        ∂Polar.sphereProbability n := SphereAnalysis.poincare hn hmL hmd
    _ ≤ ((n : ℝ) - 1)⁻¹ * ∫ u, ((n : ℝ) / 2) *
        (∫ r, ‖tangentialComponent f (u, r)‖ ^ 2 ∂ RadialGaussian.probability n hR)
        ∂Polar.sphereProbability n := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by linarith))
      exact integral_mono hi (hj.const_mul _) (radialAverage_tangential_bound (by omega) hR hf hL)
    _ = _ := by rw [integral_const_mul, ← mul_assoc, gapConstant_factor]

theorem components_energy_integral (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    (∫ u, ∫ r, (radialComponent f (u, r)) ^ 2 ∂ RadialGaussian.probability n hR
        ∂Polar.sphereProbability n) +
      (∫ u, ∫ r, ‖tangentialComponent f (u, r)‖ ^ 2 ∂ RadialGaussian.probability n hR
        ∂Polar.sphereProbability n) =
      ∫ x, ‖gradient f x‖ ^ 2 ∂probability n hn hR := by
  have hr := (radialComponent_memLp_two hn hR hf hL).integrable_sq
  have ht := (tangentialComponent_memLp_two hn hR hf hL).norm.integrable_sq
  have hg := (continuousOn_memLp n hn hR (continuous_gradient hf).continuousOn 2).norm.integrable_sq
  rw [← integral_prod _ hr, ← integral_prod _ ht, ← integral_add hr ht,
    probability_integral_product n hn hR hg.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun z => (components_energy f z).symm)

theorem poincare_contDiff_lipschitz (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    ProbabilityVariance.variance (probability n (by omega) hR) f ≤
      gapConstant n * ∫ x, ‖gradient f x‖ ^ 2 ∂probability n (by omega) hR := by
  have hn₀ : 0 < n := by omega
  let σ := Polar.sphereProbability n
  let α := RadialGaussian.probability n hR
  let : IsProbabilityMeasure σ := Polar.sphereProbability_isProbability hn₀
  have hf₂ := continuousOn_memLp n hn₀ hR hf.continuous.continuousOn 2
  have hF₂ : MemLp (fun z => f (point n z)) 2 (σ.prod α) :=
    hf₂.comp_measurePreserving (point_measurePreserving n hn₀ hR)
  have hm₂ := SphereAnalysis.sphere_function_memLp_two hn₀
    (radialAverage_lipschitz hR hf hL).lipschitzOnWith
  have hvar : ProbabilityVariance.variance (probability n hn₀ hR) f =
      ProbabilityVariance.variance (σ.prod α) (fun z => f (point n z)) := by
    unfold ProbabilityVariance.variance
    rw [probability_integral_product n hn₀ hR hf₂.integrable_sq.aestronglyMeasurable,
      probability_integral_product n hn₀ hR hf₂.aestronglyMeasurable]
  have hdecomp := ProbabilityVariance.product_variance
    (hF₂.integrable (by norm_num)) hF₂.integrable_sq hm₂.integrable_sq
  have hvi := ProbabilityVariance.fiber_variance_integrable hF₂.integrable_sq hm₂.integrable_sq
  have hri := (radialComponent_memLp_two hn₀ hR hf hL).integrable_sq.integral_prod_left
  have hray : (∫ u : Polar.UnitSphere n, ProbabilityVariance.variance α
      (fun r => f (r • (u : Space n))) ∂σ) ≤
      (1 / 2 : ℝ) * ∫ u, ∫ r, radialComponent f (u, r) ^ 2 ∂α ∂σ := by
    rw [← integral_const_mul]
    exact integral_mono hvi (hri.const_mul _) (ray_variance_gap hR hf)
  have hmean := radialAverage_variance_gap hn hR hf hL
  rw [hvar, hdecomp]
  calc
    _ ≤ (1 / 2 : ℝ) * (∫ u, ∫ r, radialComponent f (u, r) ^ 2 ∂α ∂σ) +
        gapConstant n * (∫ u, ∫ r, ‖tangentialComponent f (u, r)‖ ^ 2 ∂α ∂σ) :=
      add_le_add hray hmean
    _ ≤ gapConstant n * (∫ u, ∫ r, radialComponent f (u, r) ^ 2 ∂α ∂σ) +
        gapConstant n * (∫ u, ∫ r, ‖tangentialComponent f (u, r)‖ ^ 2 ∂α ∂σ) := by
      apply add_le_add _ le_rfl
      exact mul_le_mul_of_nonneg_right (gapConstant_ge_half hn)
        (integral_nonneg fun u => integral_nonneg fun r => sq_nonneg _)
    _ = _ := by rw [← mul_add, components_energy_integral hn₀ hR hf hL]

end HotSpots.GaussianBall
