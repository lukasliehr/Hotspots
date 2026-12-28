import HotSpots.Heat.Gradient.DirectionalSquare

/-! Coordinate diffusion and its exact square-product residual. The directions
can be spatial vectors in the product of time and Euclidean space. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def diffusion (e : ι → E) (b : ι → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, directional (e i) (directional (e i) f) x - ∑ i, b i x * directional (e i) f x

def residual (e : ι → E) (b : ι → E → ℝ) (τ : E) (f : E → ℝ) (x : E) : ℝ :=
  directional τ f x - diffusion e b f x

theorem diffusion_square (e : ι → E) (b : ι → E → ℝ) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    diffusion e b (fun y => f y ^ 2) x =
      2 * f x * diffusion e b f x + 2 * ∑ i, (directional (e i) f x) ^ 2 := by
  unfold diffusion
  simp_rw [directional_square_second hf, directional_square (hf.differentiableAt (by norm_num))]
  rw [Finset.sum_add_distrib]
  simp_rw [← mul_assoc, ← Finset.mul_sum]
  have hs : (∑ i, b i x * 2 * f x * directional (e i) f x) =
      2 * f x * ∑ i, b i x * directional (e i) f x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  have hq : (∑ i, 2 * directional (e i) f x * directional (e i) f x) =
      2 * ∑ i, directional (e i) f x ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hq]
  ring

theorem residual_square (e : ι → E) (b : ι → E → ℝ) (τ : E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    residual e b τ (fun y => f y ^ 2) x =
      2 * f x * residual e b τ f x - 2 * ∑ i, directional (e i) f x ^ 2 := by
  unfold residual
  rw [directional_square (hf.differentiableAt (by norm_num)), diffusion_square e b hf]
  ring

end HotSpots.ClassicalPDE
