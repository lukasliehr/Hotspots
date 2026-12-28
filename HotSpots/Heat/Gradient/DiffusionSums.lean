import HotSpots.Heat.Gradient.FiniteDiffusionCalculus

/-! Finite-sum linearity for the coordinate diffusion and time residual. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem directional_sum_second (s : Finset κ) {F : κ → E → ℝ} {x : E}
    (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (F j) x) (u v : E) :
    directional u (directional v (fun y => ∑ j ∈ s, F j y)) x =
      ∑ j ∈ s, directional u (directional v (F j)) x := by
  have h := congrArg (fun L => L ![u, v]) (iteratedFDeriv_fun_sum_apply hf)
  rw [directional_second (ContDiffAt.sum hf)]
  calc
    _ = ∑ j ∈ s, (fderiv ℝ (fderiv ℝ (F j)) x) u v := by
      simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sum_apply] using h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [directional_second (hf j hj)]

theorem diffusion_sum (e : ι → E) (b : ι → E → ℝ) (s : Finset κ) {F : κ → E → ℝ} {x : E}
    (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (F j) x) :
    diffusion e b (fun y => ∑ j ∈ s, F j y) x = ∑ j ∈ s, diffusion e b (F j) x := by
  calc
    _ = (∑ j ∈ s, ∑ i, directional (e i) (directional (e i) (F j)) x) -
        ∑ j ∈ s, ∑ i, b i x * directional (e i) (F j) x := by
      unfold diffusion
      simp_rw [directional_sum_second s hf, directional_sum s (fun j hj => (hf j hj).differentiableAt (by norm_num)),
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    _ = _ := by rw [← Finset.sum_sub_distrib]; rfl

theorem residual_sum (e : ι → E) (b : ι → E → ℝ) (τ : E) (s : Finset κ) {F : κ → E → ℝ} {x : E}
    (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (F j) x) :
    residual e b τ (fun y => ∑ j ∈ s, F j y) x = ∑ j ∈ s, residual e b τ (F j) x := by
  unfold residual
  rw [directional_sum s (fun j hj => (hf j hj).differentiableAt (by norm_num)), diffusion_sum e b s hf,
    Finset.sum_sub_distrib]

end HotSpots.ClassicalPDE
