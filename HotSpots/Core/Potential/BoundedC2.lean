import HotSpots.Core.Potential.BoundedLipschitzProduct
import HotSpots.Core.Potential.SmoothTransitionBounds

/-! Bounded C² functions with globally Lipschitz derivative, and their elementary algebra. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff NNReal

namespace HotSpots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure BoundedC2 (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  bounds : ∃ C₀ C₁ C₂ : ℝ≥0, (∀ x, ‖f x‖ ≤ (C₀ : ℝ)) ∧
    LipschitzWith C₁ f ∧ LipschitzWith C₂ (fderiv ℝ f)

namespace BoundedC2

theorem const (c : ℝ) : BoundedC2 (fun _ : E => c) := by
  refine ⟨contDiff_const, ‖c‖₊, 0, 0, fun _ => le_rfl, LipschitzWith.const c, ?_⟩
  rw [fderiv_fun_const]
  exact LipschitzWith.const (0 : E →L[ℝ] ℝ)

theorem sub {f g : E → ℝ} (hf : BoundedC2 f) (hg : BoundedC2 g) :
    BoundedC2 (fun x => f x - g x) := by
  obtain ⟨F, Lf, Df, hF, hLf, hDf⟩ := hf.bounds
  obtain ⟨G, Lg, Dg, hG, hLg, hDg⟩ := hg.bounds
  refine ⟨hf.smooth.sub hg.smooth, F + G, Lf + Lg, Df + Dg, ?_, hLf.sub hLg, ?_⟩
  · intro x
    exact (norm_sub_le _ _).trans (add_le_add (hF x) (hG x))
  · have he : fderiv ℝ (fun x => f x - g x) = fun x => fderiv ℝ f x - fderiv ℝ g x := by
      funext x
      exact fderiv_fun_sub (hf.smooth.differentiable (by norm_num) x)
        (hg.smooth.differentiable (by norm_num) x)
    rw [he]
    exact hDf.sub hDg

theorem mul {f g : E → ℝ} (hf : BoundedC2 f) (hg : BoundedC2 g) :
    BoundedC2 (fun x => f x * g x) := by
  obtain ⟨F, Lf, Df, hF, hLf, hDf⟩ := hf.bounds
  obtain ⟨G, Lg, Dg, hG, hLg, hDg⟩ := hg.bounds
  have hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ (Lf : ℝ) := fun _ => norm_fderiv_le_of_lipschitz ℝ hLf
  have hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ (Lg : ℝ) := fun _ => norm_fderiv_le_of_lipschitz ℝ hLg
  refine ⟨hf.smooth.mul hg.smooth, F * G, F * Lg + G * Lf,
    (F * Dg + Lg * Lf) + (G * Df + Lf * Lg), ?_, ?_, ?_⟩
  · intro x
    rw [norm_mul]
    exact mul_le_mul (hF x) (hG x) (norm_nonneg _) F.coe_nonneg
  · simpa only [smul_eq_mul] using lipschitz_smul_of_bounded hLf hLg hF hG
  · have he : fderiv ℝ (fun x => f x * g x) =
        fun x => f x • fderiv ℝ g x + g x • fderiv ℝ f x := by
      funext x
      exact fderiv_fun_mul (hf.smooth.differentiable (by norm_num) x)
        (hg.smooth.differentiable (by norm_num) x)
    rw [he]
    exact (lipschitz_smul_of_bounded hLf hDg hF hg').add
      (lipschitz_smul_of_bounded hLg hDf hG hf')

theorem derivative_bounds {f : E → ℝ} (hf : BoundedC2 f) :
    ∃ C₁ C₂ : ℝ≥0, (∀ x, ‖fderiv ℝ f x‖ ≤ (C₁ : ℝ)) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (C₂ : ℝ)) := by
  obtain ⟨_, C₁, C₂, _, h₁, h₂⟩ := hf.bounds
  exact ⟨C₁, C₂, fun _ => norm_fderiv_le_of_lipschitz ℝ h₁,
    fun _ => norm_fderiv_le_of_lipschitz ℝ h₂⟩

theorem transition_affine (ℓ : E →L[ℝ] ℝ) (b : ℝ) :
    BoundedC2 (fun x => Real.smoothTransition (ℓ x + b)) := by
  obtain ⟨C₁, C₂, h₁, h₂⟩ := SmoothTransition.lipschitz_and_derivative_lipschitz
  have harg : LipschitzWith ‖ℓ‖₊ (fun x => ℓ x + b) := by
    simpa using ℓ.lipschitz.add (LipschitzWith.const b)
  have he : fderiv ℝ (fun x => Real.smoothTransition (ℓ x + b)) =
      fun x => deriv Real.smoothTransition (ℓ x + b) • ℓ := by
    funext x
    exact (((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable
      one_ne_zero (ℓ x + b)).hasDerivAt.comp_hasFDerivAt x
        (ℓ.hasFDerivAt.add_const b)).fderiv
  let S : ℝ →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight ℓ
  refine ⟨Real.smoothTransition.contDiff.comp (ℓ.contDiff.add contDiff_const),
    1, C₁ * ‖ℓ‖₊, ‖S‖₊ * (C₂ * ‖ℓ‖₊), ?_, h₁.comp harg, ?_⟩
  · intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _),
      NNReal.coe_one] using Real.smoothTransition.le_one (ℓ x + b)
  · rw [he]
    exact S.lipschitz.comp (h₂.comp harg)

end BoundedC2
end HotSpots
