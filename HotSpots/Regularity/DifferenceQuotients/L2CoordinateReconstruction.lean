import HotSpots.Heat.Approximation.L2CoordinateBasis

/-! Finite scalar L2 coordinate arrays reconstruct the actual vector L2 class. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Coordinates
variable {α E I : Type*} [MeasurableSpace α] (μ : Measure α)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
  (e : OrthonormalBasis I ℝ E)

def reconstruct (g : I → Lp ℝ 2 μ) : Lp E 2 μ := ∑ i, lift μ e i (g i)

theorem coordinate_reconstruct (g : I → Lp ℝ 2 μ) (i : I) :
    coordinate μ e i (reconstruct μ e g) = g i := by
  classical
  rw [reconstruct, map_sum]
  simp only [coordinate_lift, orthonormal_iff_ite.mp e.orthonormal]
  simp

theorem reconstruct_coordinate (G : Lp E 2 μ) :
    reconstruct μ e (fun i => coordinate μ e i G) = G := by
  apply sub_eq_zero.mp
  apply coordinate_separates μ e
  intro i
  rw [map_sub, coordinate_reconstruct, sub_self]

theorem reconstruct_norm_sq (g : I → Lp ℝ 2 μ) :
    ‖reconstruct μ e g‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [reconstruct]
  simp only [sum_inner, lift_inner, coordinate_reconstruct, real_inner_self_eq_norm_sq]

theorem reconstruct_coordinate_ae (g : I → Lp ℝ 2 μ) (i : I) :
    (fun x => inner ℝ (e i) (reconstruct μ e g x)) =ᵐ[μ] g i := by
  have h := coordinate_ae μ e i (reconstruct μ e g)
  rw [coordinate_reconstruct] at h
  exact h.symm

end HotSpots.L2Coordinates
