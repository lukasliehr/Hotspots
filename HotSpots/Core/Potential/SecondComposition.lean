import HotSpots.Core.Potential.CoreParameter
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The actual second derivative of a composition and its sharp operator bound. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace HotSpots.SecondComposition

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_comp_left_le (A : F →L[ℝ] G) :
    ‖ContinuousLinearMap.compL ℝ E F G A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro B
  exact ContinuousLinearMap.opNorm_comp_le A B

theorem norm_comp_right_le (A : E →L[ℝ] F) :
    ‖(ContinuousLinearMap.compL ℝ E F G).flip A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro B
  change ‖B.comp A‖ ≤ ‖A‖ * ‖B‖
  simpa only [mul_comm] using ContinuousLinearMap.opNorm_comp_le B A

def secondMap (f : E → F) (g : F → G) (x : E) : E →L[ℝ] E →L[ℝ] G :=
  (ContinuousLinearMap.compL ℝ E F G (fderiv ℝ g (f x))).comp (fderiv ℝ (fderiv ℝ f) x) +
    ((ContinuousLinearMap.compL ℝ E F G).flip (fderiv ℝ f x)).comp
      ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x))

theorem hasFDerivAt_fderiv_comp {f : E → F} {g : F → G}
    (hf : Differentiable ℝ f) (hg : ContDiff ℝ 2 g) {x : E}
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) x) :
    HasFDerivAt (fderiv ℝ (g ∘ f)) (secondMap f g x) x := by
  have hg₁ : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg₂ : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hc := ((hg₂.differentiable one_ne_zero (f x)).hasFDerivAt.comp x (hf x).hasFDerivAt).clm_comp
    hf'.hasFDerivAt
  have he : fderiv ℝ (g ∘ f) = fun z => (fderiv ℝ g (f z)).comp (fderiv ℝ f z) := by
    funext z
    exact fderiv_comp z (hg₁ (f z)) (hf z)
  rw [he]
  exact hc

theorem secondMap_norm_le (f : E → F) (g : F → G) (x : E) :
    ‖secondMap f g x‖ ≤ ‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
      ‖fderiv ℝ (fderiv ℝ g) (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 := by
  unfold secondMap
  calc
    _ ≤ ‖(ContinuousLinearMap.compL ℝ E F G (fderiv ℝ g (f x))).comp (fderiv ℝ (fderiv ℝ f) x)‖ +
        ‖((ContinuousLinearMap.compL ℝ E F G).flip (fderiv ℝ f x)).comp
          ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x))‖ := by
      exact norm_add_le
        ((ContinuousLinearMap.compL ℝ E F G (fderiv ℝ g (f x))).comp (fderiv ℝ (fderiv ℝ f) x))
        (((ContinuousLinearMap.compL ℝ E F G).flip (fderiv ℝ f x)).comp
          ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x)))
    _ ≤ ‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
        ‖fderiv ℝ f x‖ * (‖fderiv ℝ (fderiv ℝ g) (f x)‖ * ‖fderiv ℝ f x‖) := by
      apply add_le_add
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_comp_left_le _) (norm_nonneg _))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (norm_comp_right_le _) (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem norm_second_fderiv_comp_le {f : E → F} {g : F → G}
    (hf : Differentiable ℝ f) (hg : ContDiff ℝ 2 g) {x : E}
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) x) :
    ‖fderiv ℝ (fderiv ℝ (g ∘ f)) x‖ ≤
      ‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
        ‖fderiv ℝ (fderiv ℝ g) (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 := by
  rw [(hasFDerivAt_fderiv_comp hf hg hf').fderiv]
  exact secondMap_norm_le f g x

end HotSpots.SecondComposition
