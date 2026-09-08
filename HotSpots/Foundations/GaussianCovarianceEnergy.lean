import HotSpots.Foundations.GaussianCovarianceDifferentiation

/-! Continuity of the gradient correlation and its sharp energy upper bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.StandardGaussian

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem gradientPair_integral_continuous (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    Continuous (fun t => ∫ z, gradientPair f t z ∂(probability d).prod (probability d)) := by
  apply continuous_of_dominated (bound := fun _ => (L : ℝ) ^ 2)
    (fun t => (gradientPair_continuous hf t).aestronglyMeasurable)
    (fun t => Eventually.of_forall (gradientPair_bound hL t)) (integrable_const _)
  apply Eventually.of_forall
  intro z
  have hm : Continuous (fun t : ℝ => rotatedFirst d t z) := by unfold rotatedFirst; fun_prop
  exact continuous_const.inner ((continuous_gradient hf).comp hm)

theorem gradient_energy_integrable (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    Integrable (fun x => ‖gradient f x‖ ^ 2) (probability d) := by
  apply Integrable.of_bound ((continuous_gradient hf).norm.pow 2).aestronglyMeasurable ((L : ℝ) ^ 2)
  apply Eventually.of_forall
  intro x
  change ‖‖gradient f x‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (LipschitzAnalysis.norm_gradient_le hL x) 2

theorem gradientPair_integral_le_energy (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f) (t : ℝ) :
    (∫ z, gradientPair f t z ∂(probability d).prod (probability d)) ≤
      ∫ x, ‖gradient f x‖ ^ 2 ∂probability d := by
  have hE := gradient_energy_integrable hf hL
  have hfirst : Integrable (fun z : Space d × Space d => ‖gradient f z.1‖ ^ 2)
      ((probability d).prod (probability d)) :=
    measurePreserving_fst.integrable_comp_of_integrable hE
  have hmp : MeasurePreserving (rotatedFirst d t)
      ((probability d).prod (probability d)) (probability d) :=
    ⟨(rotatedFirst_continuous d t).measurable, rotatedFirst_map d t⟩
  have hrot : Integrable (fun z : Space d × Space d => ‖gradient f (rotatedFirst d t z)‖ ^ 2)
      ((probability d).prod (probability d)) := hmp.integrable_comp_of_integrable hE
  calc
    _ ≤ ∫ z, (‖gradient f z.1‖ ^ 2 + ‖gradient f (rotatedFirst d t z)‖ ^ 2) / 2
        ∂(probability d).prod (probability d) := by
      apply integral_mono (gradientPair_integrable hf hL t) ((hfirst.add hrot).div_const 2)
      intro z
      have hi := real_inner_le_norm (gradient f z.1) (gradient f (rotatedFirst d t z))
      change inner ℝ (gradient f z.1) (gradient f (rotatedFirst d t z)) ≤
        (‖gradient f z.1‖ ^ 2 + ‖gradient f (rotatedFirst d t z)‖ ^ 2) / 2
      nlinarith [sq_nonneg (‖gradient f z.1‖ - ‖gradient f (rotatedFirst d t z)‖)]
    _ = _ := by
      rw [integral_div, integral_add hfirst hrot,
        integral_fun_fst (μ := probability d) (ν := probability d) (fun x => ‖gradient f x‖ ^ 2),
        rotatedFirst_integral d t hE.aestronglyMeasurable]
      simp

end HotSpots.StandardGaussian
