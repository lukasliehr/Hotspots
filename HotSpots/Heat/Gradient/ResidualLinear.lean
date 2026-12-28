import HotSpots.Heat.Gradient.DiffusionProduct

/-! Addition, scalar multiplication and constants for the actual coordinate
parabolic residual. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {f g : E → ℝ} {x : E}

theorem directional_add_second (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    directional u (directional v (fun y => f y + g y)) x =
      directional u (directional v f) x + directional u (directional v g) x := by
  have h := congrArg (fun L => L ![u, v]) (fun_iteratedFDeriv_add_apply hf hg)
  rw [directional_second (hf.add hg), directional_second hf, directional_second hg]
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply] using h

theorem directional_const_smul_second (hf : ContDiffAt ℝ 2 f x) (a : ℝ) (u v : E) :
    directional u (directional v (fun y => a • f y)) x = a * directional u (directional v f) x := by
  have h := congrArg (fun L => L ![u, v]) (iteratedFDeriv_const_smul_apply' (a := a) hf)
  rw [directional_second (hf.const_smul a), directional_second hf]
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, smul_eq_mul] using h

theorem residual_add (e : ι → E) (b : ι → E → ℝ) (τ : E)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    residual e b τ (fun y => f y + g y) x = residual e b τ f x + residual e b τ g x := by
  unfold residual diffusion
  simp_rw [directional_add (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    directional_add_second hf hg, mul_add, Finset.sum_add_distrib]
  ring

theorem residual_const_smul (e : ι → E) (b : ι → E → ℝ) (τ : E)
    (hf : ContDiffAt ℝ 2 f x) (a : ℝ) :
    residual e b τ (fun y => a • f y) x = a * residual e b τ f x := by
  unfold residual diffusion
  simp_rw [directional_const_smul (hf.differentiableAt (by norm_num)), directional_const_smul_second hf,
    smul_eq_mul]
  have he : (∑ i, b i x * (a * directional (e i) f x)) = a * ∑ i, b i x * directional (e i) f x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, ← Finset.mul_sum]
  ring

theorem residual_const (e : ι → E) (b : ι → E → ℝ) (τ : E) (a : ℝ) (x : E) :
    residual e b τ (fun _ => a) x = 0 := by
  have hc (v : E) : directional v (fun _ : E => a) = fun _ => (0 : ℝ) := by
    funext y
    simp [directional]
  simp [residual, diffusion, hc, directional]

end HotSpots.ClassicalPDE
