import HotSpots.Heat.Gradient.FiniteDiffusionCalculus

/-! Differentiating the coordinate heat equation: third partials commute,
and differentiating the drift contributes its Hessian coefficients. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {f : E → ℝ} {x : E}

theorem directional_diffusion (e : ι → E) (b : ι → E → ℝ) (v : E)
    (hf : ContDiffAt ℝ 3 f x) (hb : ∀ i, DifferentiableAt ℝ (b i) x) :
    directional v (diffusion e b f) x = diffusion e b (directional v f) x -
      ∑ i, directional v (b i) x * directional (e i) f x := by
  have h1 (i : ι) : ContDiffAt ℝ 2 (directional (e i) f) x :=
    directional_contDiffAt hf (by norm_num) (e i)
  have h2 (i : ι) : DifferentiableAt ℝ (directional (e i) (directional (e i) f)) x :=
    (directional_contDiffAt (h1 i) (m := 1) (by norm_num) (e i)).differentiableAt (by norm_num)
  have hB (i : ι) : DifferentiableAt ℝ (fun y => b i y * directional (e i) f y) x :=
    (hb i).mul ((h1 i).differentiableAt (by norm_num))
  change directional v (fun y => (∑ i, directional (e i) (directional (e i) f) y) -
    ∑ i, b i y * directional (e i) f y) x = _
  rw [directional_sub (DifferentiableAt.fun_sum (fun i _ => h2 i))
    (DifferentiableAt.fun_sum (fun i _ => hB i)) v,
    directional_sum Finset.univ (fun i _ => h2 i),
    directional_sum Finset.univ (fun i _ => hB i)]
  simp_rw [directional_third_swap hf v, directional_mul (hb _) ((h1 _).differentiableAt (by norm_num)),
    directional_commute (hf.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)) v]
  unfold diffusion
  rw [Finset.sum_add_distrib]
  ring

theorem differentiated_heat_residual (e : ι → E) (b : ι → E → ℝ) (τ v : E)
    (hf : ContDiffAt ℝ 3 f x) (hb : ∀ i, DifferentiableAt ℝ (b i) x)
    (heq : directional τ f =ᶠ[𝓝 x] diffusion e b f) :
    residual e b τ (directional v f) x =
      -(∑ i, directional v (b i) x * directional (e i) f x) := by
  have h := directional_congr heq v
  rw [directional_commute (hf.of_le (by norm_num)) v τ, directional_diffusion e b v hf hb] at h
  unfold residual
  linarith

end HotSpots.ClassicalPDE
