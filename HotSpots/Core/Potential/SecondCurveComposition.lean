import HotSpots.Core.Potential.SecondComposition

/-! The second chain rule for a curve, with a pointwise norm estimate. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace HotSpots.SecondComposition

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivAt_deriv_comp {q : ℝ → E} {g : E → F}
    (hq : Differentiable ℝ q) (hg : ContDiff ℝ 2 g) {t : ℝ}
    (hq' : DifferentiableAt ℝ (deriv q) t) :
    HasDerivAt (deriv (g ∘ q))
      (fderiv ℝ (fderiv ℝ g) (q t) (deriv q t) (deriv q t) +
        fderiv ℝ g (q t) (deriv (deriv q) t)) t := by
  have hg₁ : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg₂ : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have he : deriv (g ∘ q) = fun s => fderiv ℝ g (q s) (deriv q s) := by
    funext s
    exact ((hg₁ (q s)).hasFDerivAt.comp_hasDerivAt s (hq s).hasDerivAt).deriv
  rw [he]
  exact (((hg₂.differentiable one_ne_zero (q t)).hasFDerivAt).comp_hasDerivAt t
    (hq t).hasDerivAt).clm_apply hq'.hasDerivAt

theorem norm_second_deriv_comp_le {q : ℝ → E} {g : E → F}
    (hq : Differentiable ℝ q) (hg : ContDiff ℝ 2 g) {t : ℝ}
    (hq' : DifferentiableAt ℝ (deriv q) t) :
    ‖deriv (deriv (g ∘ q)) t‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) (q t)‖ * ‖deriv q t‖ ^ 2 +
        ‖fderiv ℝ g (q t)‖ * ‖deriv (deriv q) t‖ := by
  rw [(hasDerivAt_deriv_comp hq hg hq').deriv]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ g) (q t) (deriv q t) (deriv q t)‖ +
        ‖fderiv ℝ g (q t) (deriv (deriv q) t)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ g) (q t)‖ * ‖deriv q t‖ * ‖deriv q t‖ +
        ‖fderiv ℝ g (q t)‖ * ‖deriv (deriv q) t‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm₂ _ _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ = _ := by ring

end HotSpots.SecondComposition
