import HotSpots.Heat.Gradient.DirectionalCalculus

/-! Gradient differentials and their Hessian pairings. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ} {f : Space d → ℝ} {x : Space d} {m n : ℕ∞ω}

theorem gradient_contDiffAt (hf : ContDiffAt ℝ n f x) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (gradient f) x := by
  exact (InnerProductSpace.toDual ℝ (Space d)).symm.contDiff.contDiffAt.comp x (hf.fderiv_right h)

theorem gradient_differentiableAt (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x :=
  (gradient_contDiffAt hf (m := 1) (by norm_num)).differentiableAt (by norm_num)

theorem gradient_differential_inner (hf : ContDiffAt ℝ 2 f x) (v w : Space d) :
    inner ℝ ((fderiv ℝ (gradient f) x) v) w = (fderiv ℝ (fderiv ℝ f) x) v w := by
  have hpair : (fun y => inner ℝ (gradient f y) w) = directional w f := by
    funext y
    exact inner_gradient_left
  have h := (gradient_differentiableAt hf).hasFDerivAt.inner ℝ (hasFDerivAt_const w x)
  have he := congrArg (fun L : Space d →L[ℝ] ℝ => L v) h.fderiv
  rw [hpair, directional_fderiv hf] at he
  simpa using he.symm

theorem gradient_differential_symmetric (hf : ContDiffAt ℝ 2 f x) (v w : Space d) :
    inner ℝ ((fderiv ℝ (gradient f) x) v) w = inner ℝ ((fderiv ℝ (gradient f) x) w) v := by
  rw [gradient_differential_inner hf, gradient_differential_inner hf]
  exact hf.isSymmSndFDerivAt (by norm_num) v w

theorem gradient_square_derivative (hf : ContDiffAt ℝ 2 f x) (v : Space d) :
    directional v (fun y => ‖gradient f y‖ ^ 2) x =
      2 * inner ℝ (gradient f x) ((fderiv ℝ (gradient f) x) v) := by
  have h := (gradient_differentiableAt hf).hasFDerivAt.norm_sq
  rw [directional, h.fderiv]
  simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  ring

end HotSpots.ClassicalPDE
