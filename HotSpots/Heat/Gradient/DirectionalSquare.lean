import HotSpots.Heat.Gradient.DirectionalCalculus

/-! Second product derivatives and finite sums for coordinate diffusion. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x : E}

theorem directional_sum {ι : Type*} (s : Finset ι) {F : ι → E → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (v : E) :
    directional v (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, directional v (F i) x := by
  unfold directional
  rw [fderiv_fun_sum hf]
  simp

theorem directional_square_second (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    directional u (directional v (fun y => f y ^ 2)) x =
      2 * directional u f x * directional v f x + 2 * f x * directional u (directional v f) x := by
  have hd := hf.differentiableAt (by norm_num)
  have hv := (directional_contDiffAt hf (m := 1) (by norm_num) v).differentiableAt (by norm_num)
  have he : directional v (fun y => f y ^ 2) =ᶠ[𝓝 x]
      fun y => (2 : ℝ) • (f y * directional v f y) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    rw [directional_square (hy.differentiableAt (by norm_num))]
    simp only [smul_eq_mul]
    ring
  have hmul : DifferentiableAt ℝ (fun y => f y * directional v f y) x := hd.mul hv
  rw [directional_congr he u, directional_const_smul hmul, directional_mul hd hv]
  simp only [smul_eq_mul]
  ring

end HotSpots.ClassicalPDE
