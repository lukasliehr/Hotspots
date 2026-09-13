import HotSpots.Foundations.RadialProjectionLaplacian

/-! The pointwise C2 product rule for the actual Euclidean Laplacian. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
open ClassicalPDE
variable {n : ℕ} {F G : Space n → ℝ} {z : Space n}

theorem gradient_product (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    gradient (fun w => F w * G w) z = F z • gradient G z + G z • gradient F z := by
  have hh := hF.hasFDerivAt.mul hG.hasFDerivAt
  change HasFDerivAt (fun w => F w * G w) _ z at hh
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hh.fderiv]
  simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul,
    inner_add_left, real_inner_smul_left, inner_gradient_left]

theorem laplacian_product (hF : ContDiffAt ℝ 2 F z) (hG : ContDiffAt ℝ 2 G z) :
    (Δ (fun w => F w * G w)) z = F z * (Δ G) z + G z * (Δ F) z +
      2 * inner ℝ (gradient F z) (gradient G z) := by
  have hh := (hF.differentiableAt (by norm_num)).hasFDerivAt.smul
    (gradient_differentiableAt hG).hasFDerivAt
  have hk := (hG.differentiableAt (by norm_num)).hasFDerivAt.smul
    (gradient_differentiableAt hF).hasFDerivAt
  have hd := hh.add hk
  change HasFDerivAt (fun w => F w • gradient G w + G w • gradient F w) _ z at hd
  have heq : gradient (fun w => F w * G w) =ᶠ[𝓝 z]
      (fun w => F w • gradient G w + G w • gradient F w) := by
    filter_upwards [hF.eventually (by norm_num), hG.eventually (by norm_num)] with w hwF hwG
    exact gradient_product (hwF.differentiableAt (by norm_num)) (hwG.differentiableAt (by norm_num))
  rw [laplacian_eq_coordinateTrace (hF.mul hG), heq.fderiv_eq, hd.fderiv]
  simp only [coordinateTrace_add, coordinateTrace_smul, coordinateTrace_rank,
    ← laplacian_eq_coordinateTrace hF, ← laplacian_eq_coordinateTrace hG,
    ← inner_gradient_left, real_inner_comm]
  ring

end HotSpots.RadialProjection
