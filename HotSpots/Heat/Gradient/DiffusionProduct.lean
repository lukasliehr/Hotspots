import HotSpots.Heat.Gradient.FiniteDiffusionCalculus
import HotSpots.Heat.Gradient.DirectionalProduct

/-! The diffusion and time residual product formulas. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {f g : E → ℝ} {x : E}

theorem diffusion_eq_sum (e : ι → E) (b : ι → E → ℝ) (f : E → ℝ) (x : E) :
    diffusion e b f x = ∑ i, (directional (e i) (directional (e i) f) x - b i x * directional (e i) f x) := by
  rw [diffusion, Finset.sum_sub_distrib]

theorem diffusion_mul (e : ι → E) (b : ι → E → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    diffusion e b (fun y => f y * g y) x =
      f x * diffusion e b g x + g x * diffusion e b f x +
      2 * ∑ i, directional (e i) f x * directional (e i) g x := by
  simp_rw [diffusion_eq_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [directional_mul_second hf hg, directional_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
  ring

theorem residual_mul (e : ι → E) (b : ι → E → ℝ) (τ : E)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    residual e b τ (fun y => f y * g y) x =
      f x * residual e b τ g x + g x * residual e b τ f x -
      2 * ∑ i, directional (e i) f x * directional (e i) g x := by
  unfold residual
  rw [directional_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)), diffusion_mul e b hf hg]
  ring

end HotSpots.ClassicalPDE
