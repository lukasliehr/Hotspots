import HotSpots.Heat.Gradient.DirectionalSquare

/-! The four terms in a second directional product derivative. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {x : E}

theorem directional_mul_second (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    directional u (directional v (fun y => f y * g y)) x =
      f x * directional u (directional v g) x + directional u f x * directional v g x +
      directional v f x * directional u g x + directional u (directional v f) x * g x := by
  have hfd := hf.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  have hdv (F : E → ℝ) (hF : ContDiffAt ℝ 2 F x) : DifferentiableAt ℝ (directional v F) x :=
    (directional_contDiffAt hF (m := 1) (by norm_num) v).differentiableAt (by norm_num)
  have he : directional v (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y * directional v g y + directional v f y * g y := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hy hy'
    exact directional_mul (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num)) v
  have h1 : DifferentiableAt ℝ (fun y => f y * directional v g y) x := hfd.mul (hdv g hg)
  have h2 : DifferentiableAt ℝ (fun y => directional v f y * g y) x := (hdv f hf).mul hgd
  rw [directional_congr he u, directional_add h1 h2,
    directional_mul hfd (hdv g hg), directional_mul (hdv f hf) hgd]
  ring

end HotSpots.ClassicalPDE
