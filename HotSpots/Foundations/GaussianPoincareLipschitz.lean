import HotSpots.Foundations.GaussianMollifierApproximation

/-! The sharp standard Gaussian variance inequality for every scalar Lipschitz function. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.StandardGaussian

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem approximation_integral_tendsto (hL : LipschitzWith L f) :
    Tendsto (fun n => ∫ x, approximation f n x ∂probability d) atTop
      (𝓝 (∫ x, f x ∂probability d)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ + (L : ℝ))
    (fun n => (approximation_contDiff hL n).continuous.aestronglyMeasurable)
    (((lipschitz_memLp_two hL).integrable (by norm_num)).norm.add (integrable_const _))
    (fun n => Eventually.of_forall (approximation_bound hL n))
  exact Eventually.of_forall (approximation_tendsto hL)

theorem approximation_square_integral_tendsto (hL : LipschitzWith L f) :
    Tendsto (fun n => ∫ x, (approximation f n x) ^ 2 ∂probability d) atTop
      (𝓝 (∫ x, (f x) ^ 2 ∂probability d)) := by
  have hB : Integrable (fun x => (‖f x‖ + (L : ℝ)) ^ 2) (probability d) :=
    ((lipschitz_memLp_two hL).norm.add (memLp_const (L : ℝ))).integrable_sq
  apply tendsto_integral_of_dominated_convergence (fun x => (‖f x‖ + (L : ℝ)) ^ 2)
    (fun n => ((approximation_contDiff hL n).continuous.pow 2).aestronglyMeasurable) hB
  · intro n
    apply Eventually.of_forall
    intro x
    change ‖approximation f n x ^ 2‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (approximation_bound hL n x) 2
  · exact Eventually.of_forall fun x => (approximation_tendsto hL x).pow 2

theorem approximation_variance_tendsto (hL : LipschitzWith L f) :
    Tendsto (fun n => ProbabilityVariance.variance (probability d) (approximation f n)) atTop
      (𝓝 (ProbabilityVariance.variance (probability d) f)) :=
  (approximation_square_integral_tendsto hL).sub ((approximation_integral_tendsto hL).pow 2)

theorem approximation_energy_tendsto (hL : LipschitzWith L f) :
    Tendsto (fun n => ∫ x, ‖gradient (approximation f n) x‖ ^ 2 ∂probability d) atTop
      (𝓝 (∫ x, ‖gradient f x‖ ^ 2 ∂probability d)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (L : ℝ) ^ 2)
    (fun n => ((continuous_gradient ((approximation_contDiff hL n).of_le (by simp))).norm.pow 2).aestronglyMeasurable)
    (integrable_const _)
  · intro n
    apply Eventually.of_forall
    intro x
    change ‖‖gradient (approximation f n) x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (approximation_gradient_bound hL n x) 2
  · filter_upwards [ae_approximation_gradient_tendsto hL] with x hx
    exact hx.norm.pow 2

theorem poincare_lipschitz (hL : LipschitzWith L f) :
    ProbabilityVariance.variance (probability d) f ≤ ∫ x, ‖gradient f x‖ ^ 2 ∂probability d := by
  apply le_of_tendsto_of_tendsto (approximation_variance_tendsto hL) (approximation_energy_tendsto hL)
  exact Eventually.of_forall fun n => poincare_contDiff_lipschitz
    ((approximation_contDiff hL n).of_le (by simp)) (approximation_lipschitz hL n)

theorem poincare_centered_lipschitz (hL : LipschitzWith L f) :
    (∫ x, (f x - ∫ y, f y ∂probability d) ^ 2 ∂probability d) ≤
      ∫ x, ‖gradient f x‖ ^ 2 ∂probability d := by
  rw [← ProbabilityVariance.variance_eq_centered (lipschitz_memLp_two hL)]
  exact poincare_lipschitz hL

theorem gradient_zero_of_not_differentiable {x : Space d} (hx : ¬ DifferentiableAt ℝ f x) :
    gradient f x = 0 := by
  simp [gradient, fderiv_zero_of_not_differentiableAt hx]

end HotSpots.StandardGaussian
