import HotSpots.Heat.Approximation.RegularLevelGraph
import HotSpots.Heat.Gradient.GradientDifferential

/-! Differentiating a unit normal; tangency cancels the derivative of its
normalizing scalar. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} {G : E → Space d} {x : E}

theorem unitNormal_differentiableAt (hG : DifferentiableAt ℝ G x) (hg : G x ≠ 0) :
    DifferentiableAt ℝ (fun y => unitNormal (G y)) x :=
  ((hG.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg)).smul hG

theorem unitNormal_tangent_inner (hG : DifferentiableAt ℝ G x) (hg : G x ≠ 0)
    (v : E) (w : Space d) (hw : inner ℝ w (G x) = 0) :
    inner ℝ w ((fderiv ℝ (fun y => unitNormal (G y)) x) v) =
      inner ℝ w ((fderiv ℝ G x) v) / ‖G x‖ := by
  have hnorm : DifferentiableAt ℝ (fun y => ‖G y‖⁻¹) x :=
    (hG.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg)
  change inner ℝ w ((fderiv ℝ (fun y => ‖G y‖⁻¹ • G y) x) v) = _
  rw [fderiv_fun_smul hnorm hG]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_right, real_inner_smul_right, hw, mul_zero, add_zero, div_eq_mul_inv]
  ring

theorem level_normal_tangent_form {q : Space d → ℝ} {x v : Space d}
    (hq : ContDiffAt ℝ 2 q x) (hg : gradient q x ≠ 0)
    (hv : inner ℝ v (gradient q x) = 0) :
    inner ℝ v ((fderiv ℝ (fun y => unitNormal (gradient q y)) x) v) =
      (fderiv ℝ (fderiv ℝ q) x) v v / ‖gradient q x‖ := by
  rw [unitNormal_tangent_inner (ClassicalPDE.gradient_differentiableAt hq) hg v v hv]
  rw [real_inner_comm, ClassicalPDE.gradient_differential_inner hq]

end HotSpots.NormalCoordinates
