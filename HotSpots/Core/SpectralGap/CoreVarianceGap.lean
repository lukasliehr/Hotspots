import HotSpots.Core.SpectralGap.ConditionalAnisotropicGap
import HotSpots.Core.SpectralGap.CoreVarianceConstants
import HotSpots.Core.SpectralGap.CoreMarginalGap

/-! The actual core anisotropic variance inequality for every original weak H1 pair. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.CoreVariance

instance cylinder_ball_finite (n : ℕ) (A R : ℝ) :
    IsFiniteMeasure (volume.restrict (Cylinder.domain A (ball (0 : Space n) R))) :=
  ⟨by
    simpa using (Cylinder.domain_bounded (A := A)
      (isBounded_ball (x := (0 : Space n)) (r := R))).measure_lt_top (μ := volume)⟩

def probability {n : ℕ} (hn : 0 < n) {D b : ℝ} (hD : 0 < D) {a : Space n → ℝ}
    (ha : ContinuousOn a (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hb : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), a y ∈ Icc 2 b) :
    WeightedSobolev.Weight (Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt (n : ℝ)))) :=
  ConditionalKernel.jointProbability (by norm_num : (0 : ℝ) < 4)
    (div_nonneg hD.le (Nat.cast_nonneg n)) isOpen_ball a ha hb
    (fun y hy => (show ‖y‖ < 2 * Real.sqrt (n : ℝ) by simpa only [mem_ball, dist_zero_right] using hy).le)
    (nonempty_ball.mpr (CoreMarginal.radius_pos hn))

instance probability_isProbability {n : ℕ} (hn : 0 < n) {D b : ℝ} (hD : 0 < D) {a : Space n → ℝ}
    (ha : ContinuousOn a (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hb : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), a y ∈ Icc 2 b) :
    IsProbabilityMeasure (probability hn hD ha hb).measure :=
  ConditionalKernel.jointProbability_isProbability _ _ _ _ _ _ _ _

theorem probability_integral {n : ℕ} (hn : 0 < n) {D b : ℝ} (hD : 0 < D) {a : Space n → ℝ}
    (ha : ContinuousOn a (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hb : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), a y ∈ Icc 2 b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Space (n + 1) → E) :
    (∫ z, F z ∂(probability hn hD ha hb).measure) =
      (∫ z in Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))),
        ConditionalKernel.jointDensity (D / (n : ℝ)) a z)⁻¹ •
        ∫ z in Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))),
          ConditionalKernel.jointDensity (D / (n : ℝ)) a z • F z := by
  unfold probability ConditionalKernel.jointProbability
  rw [BoundedWeight.integral_normalize, ConditionalKernel.jointWeight_integral]
  have hm := ConditionalKernel.jointWeight_integral (by norm_num : (0 : ℝ) < 4)
    (div_nonneg hD.le (Nat.cast_nonneg n)) isOpen_ball a ha hb
    (fun y hy => (show ‖y‖ < 2 * Real.sqrt (n : ℝ) by simpa only [mem_ball, dist_zero_right] using hy).le)
    (fun _ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at hm
  rw [hm]

theorem poincare {n : ℕ} (hn : 2 ≤ n) {D b K : ℝ} (hD : 0 < D) {a : Space n → ℝ}
    (ha : ContDiffOn ℝ 1 a (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hb : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), a y ∈ Icc 2 b)
    (hK : 0 ≤ K)
    (hg : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt (n : ℝ)), ‖gradient a y‖ ≤ K / Real.sqrt (n : ℝ))
    (hd : 0 < CoreMarginal.denominator (16 * K ^ 2) n)
    {F : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt (n : ℝ)))) F G) :
    ProbabilityVariance.variance (probability (by omega) hD ha.continuousOn hb).measure F ≤
      axialConstant D (16 * K ^ 2) n *
        (∫ z, (Cylinder.axial n (G z)) ^ 2 ∂(probability (by omega) hD ha.continuousOn hb).measure) +
      transverseConstant (16 * K ^ 2) n *
        ∫ z, ‖Cylinder.transverse n (G z)‖ ^ 2 ∂(probability (by omega) hD ha.continuousOn hb).measure := by
  have hn₀ : 0 < n := by omega
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn₀)
  have hm : 0 ≤ CoreMarginal.constant (16 * K ^ 2) n := by
    unfold CoreMarginal.constant
    exact div_nonneg (mul_nonneg (le_trans (by norm_num) (GaussianBall.gapConstant_ge_half hn))
      (by positivity)) hd.le
  have hh := ConditionalKernel.anisotropic_variance_gap (by norm_num : (0 : ℝ) < 4)
    (div_nonneg hD.le (Nat.cast_nonneg n)) isOpen_ball a ha.continuousOn hb
    (fun y hy => (show ‖y‖ < 2 * Real.sqrt (n : ℝ) by simpa only [mem_ball, dist_zero_right] using hy).le)
    (nonempty_ball.mpr (CoreMarginal.radius_pos hn₀)) isBounded_ball (convex_ball _ _) ha hK hg hm
    (CoreMarginal.variance_bound hn hD ha hb hK hg hd) (inv_pos.mpr hr) hf
  simp only [inv_inv] at hh
  have he : (IntervalPerturbation.uniformGap 4 (D / (n : ℝ)))⁻¹ *
      (1 + CoreMarginal.constant (16 * K ^ 2) n * (1 + Real.sqrt (n : ℝ)) *
        ((4 : ℝ) ^ 2 * K ^ 2 / (n : ℝ))) = axialConstant D (16 * K ^ 2) n := by
    rw [axialConstant, axialGap_eq, coupling_eq _ hn₀]
    ring
  rw [he] at hh
  exact hh

end HotSpots.CoreVariance
