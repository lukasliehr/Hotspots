import HotSpots.Foundations.WeightedSobolev

/-! The symmetric shifted quadratic form on the actual weak graph. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)

def shiftedForm (μ : ℝ) (u v : graph W) : ℝ :=
  energy W u v - μ * inner ℝ (scalarMap W u) (scalarMap W v)

theorem shiftedForm_symm (μ : ℝ) (u v : graph W) : shiftedForm W μ u v = shiftedForm W μ v u := by
  unfold shiftedForm energy
  rw [real_inner_comm (gradientMap W u) (gradientMap W v),
    real_inner_comm (scalarMap W u) (scalarMap W v)]

theorem shiftedForm_self (μ : ℝ) (u : graph W) :
    shiftedForm W μ u u = energy W u u - μ * ‖scalarMap W u‖ ^ 2 := by
  rw [shiftedForm, real_inner_self_eq_norm_sq]

theorem shiftedForm_sub_smul_self (μ a : ℝ) (w v : graph W)
    (hw : shiftedForm W μ w w = 0) (hwv : shiftedForm W μ w v = 0) :
    shiftedForm W μ (v - a • w) (v - a • w) = shiftedForm W μ v v := by
  have hvw : shiftedForm W μ v w = 0 := (shiftedForm_symm W μ v w).trans hwv
  have hexpand : shiftedForm W μ (v - a • w) (v - a • w) =
      shiftedForm W μ v v - a * shiftedForm W μ w v - a * shiftedForm W μ v w +
        a ^ 2 * shiftedForm W μ w w := by
    simp only [shiftedForm, energy, map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hexpand, hw, hwv, hvw]
  ring

end HotSpots.WeightedSobolev
