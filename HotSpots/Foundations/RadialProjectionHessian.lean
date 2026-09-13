import HotSpots.Foundations.RadialProjectionGradient
import HotSpots.Foundations.TangentialTrace

/-! Exact Hessian of a spherical pullback and its trace. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace HotSpots.RadialProjection
open SphereAnalysis ClassicalPDE
variable {n : ℕ}

def hessianMap (R r : ℝ) (u : Polar.UnitSphere n) (g : Space n)
    (H : Space n →L[ℝ] Space n) : Space n →L[ℝ] Space n :=
  (R / r) ^ 2 • ((tangentProjection u).comp (H.comp (tangentProjection u))) -
    (R / r ^ 2) • ((innerSL ℝ (u : Space n)).smulRight (tangentProjection u g) +
      inner ℝ (u : Space n) g • tangentProjection u +
      ((innerSL ℝ g).comp (tangentProjection u)).smulRight (u : Space n))

theorem pullback_hessian {F : Space n → ℝ} (hF : ContDiff ℝ 2 F)
    (R : ℝ) {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere n) :
    fderiv ℝ (gradient (pullback R F)) (r • (u : Space n)) =
      hessianMap R r u (gradient F (R • (u : Space n)))
        (fderiv ℝ (gradient F) (R • (u : Space n))) := by
  let z := r • (u : Space n)
  have hn := norm_hasFDerivAt_pos_smul hr u
  have hU := normalize_hasFDerivAt_pos_smul hr u
  have hP := project_hasFDerivAt R hr u
  have hG := (gradient_differentiableAt (hF.contDiffAt (x := project R z))).hasFDerivAt.comp z hP
  have hA : HasFDerivAt (fun w : Space n => R / ‖w‖)
      ((-R / r ^ 2) • innerSL ℝ (u : Space n)) z := by
    have hi : HasDerivAt (fun q : ℝ => R / q) (-R / r ^ 2) ‖z‖ := by
      rw [norm_pos_smul hr u]
      simpa only [div_eq_mul_inv, mul_neg, neg_mul] using (hasDerivAt_inv hr.ne').const_mul R
    exact hi.comp_hasFDerivAt z hn
  have hInner := hU.inner ℝ hG
  have hbig := hA.smul (hG.sub (hInner.smul hU))
  have hlocal : gradient (pullback R F) =ᶠ[𝓝 z]
      (fun w : Space n => (R / ‖w‖) • (gradient F (project R w) -
        inner ℝ (normalize w) (gradient F (project R w)) • normalize w)) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (pos_smul_ne_zero hr u)] with w hw
    exact gradient_formula (hF.differentiable (by norm_num)) R hw
  change HasFDerivAt (fun w : Space n => (R / ‖w‖) •
    (gradient F (project R w) - inner ℝ (normalize w) (gradient F (project R w)) • normalize w)) _ z at hbig
  rw [hlocal.fderiv_eq, hbig.fderiv]
  ext v i
  simp only [Function.comp_def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply', hessianMap, z, norm_pos_smul hr u, project_pos_smul R hr u,
    normalize_pos_smul hr u, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply,
    tangentProjection_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, map_sub, map_smul, smul_eq_mul,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, real_inner_comm]
  field_simp
  <;> ring

theorem coordinateTrace_hessianMap (R r : ℝ) (u : Polar.UnitSphere n) (g : Space n)
    (H : Space n →L[ℝ] Space n) :
    coordinateTrace (hessianMap R r u g H) =
      (R / r) ^ 2 * (coordinateTrace H - inner ℝ (u : Space n) (H u)) -
        (R / r ^ 2) * ((n : ℝ) - 1) * inner ℝ (u : Space n) g := by
  rw [hessianMap, coordinateTrace_sub, coordinateTrace_smul, coordinateTrace_smul,
    coordinateTrace_double_tangent, coordinateTrace_add, coordinateTrace_add,
    coordinateTrace_rank, coordinateTrace_rank, coordinateTrace_smul, coordinateTrace_tangent]
  simp only [innerSL_apply_apply, inner_tangentProjection, ContinuousLinearMap.comp_apply,
    tangentProjection_self, inner_zero_right]
  ring

end HotSpots.RadialProjection
