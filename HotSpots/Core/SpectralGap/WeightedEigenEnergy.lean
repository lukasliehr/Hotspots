import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! The actual weighted form identity tested against the eigenfunction itself. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K)

theorem form_eigen_energy {ν : ℝ} {u : graph W} (hu : IsFormEigenfunction W ν u) :
    energy W u u = ν * ‖scalarMap W u‖ ^ 2 := by
  rw [← variational_energy, hu.2 u, real_inner_self_eq_norm_sq]

theorem form_eigen_scalar_norm_sq_pos {ν : ℝ} {u : graph W} (hu : IsFormEigenfunction W ν u) :
    0 < ‖scalarMap W u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu.1)

end HotSpots.WeightedSobolev
