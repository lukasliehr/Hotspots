import HotSpots.Core.Normalization.CoreProductInverseRatio
import HotSpots.Core.SpectralGap.CylinderTransverseDerivative
import HotSpots.Core.Potential.GradientDerivativeTransport

/-! First derivatives of the reference-to-core logarithmic density ratio. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.CoreProduct
open Cylinder

theorem logarithmicRatio_hasFDerivAt {n : ℕ} {a : Space n → ℝ} {z : Space (n + 1)}
    (ha : DifferentiableAt ℝ a (transverse n z)) :
    HasFDerivAt (logarithmicRatio a)
      ((a (transverse n z) - 2) • axial n + axial n z • (fderiv ℝ a (transverse n z)).comp (transverse n)) z := by
  exact ((ha.hasFDerivAt.comp z (transverse n).hasFDerivAt).sub_const 2).mul (axial n).hasFDerivAt

theorem logarithmicRatio_directional {n : ℕ} {a : Space n → ℝ} {z : Space (n + 1)}
    (ha : DifferentiableAt ℝ a (transverse n z)) (v : Space (n + 1)) :
    inner ℝ (gradient (logarithmicRatio a) z) v =
      (a (transverse n z) - 2) * axial n v + axial n z * (fderiv ℝ a (transverse n z)) (transverse n v) := by
  rw [inner_gradient_left, (logarithmicRatio_hasFDerivAt ha).fderiv]
  rfl

theorem logarithmicRatio_gradient_bound {n : ℕ} {a : Space n → ℝ} {z : Space (n + 1)} {A b L : ℝ}
    (ha : DifferentiableAt ℝ a (transverse n z)) (hx : axial n z ∈ Icc 0 A)
    (hb : a (transverse n z) ∈ Icc 2 b) (hg : ‖gradient a (transverse n z)‖ ≤ L) :
    ‖gradient (logarithmicRatio a) z‖ ≤ b - 2 + A * L := by
  have haN : ‖axial n‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa using axial_norm_le n v)
  have htN : ‖transverse n‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa using transverse_norm_le n v)
  have hL : 0 ≤ L := (norm_nonneg _).trans hg
  have hf : ‖fderiv ℝ a (transverse n z)‖ ≤ L := by rwa [← norm_gradient_eq_fderiv]
  have hcomp : ‖(fderiv ℝ a (transverse n z)).comp (transverse n)‖ ≤ L :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simpa using mul_le_mul hf htN (norm_nonneg _) hL)
  rw [norm_gradient_eq_fderiv, (logarithmicRatio_hasFDerivAt ha).fderiv]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hb.1), abs_of_nonneg hx.1]
  have h₁ := mul_le_mul_of_nonneg_left haN (sub_nonneg.mpr hb.1)
  have h₂ := (mul_le_mul_of_nonneg_left hcomp hx.1).trans (mul_le_mul_of_nonneg_right hx.2 hL)
  nlinarith [hb.2]

theorem logarithmicRatio_gradient_zero {n : ℕ} {a : Space n → ℝ} {z : Space (n + 1)}
    (ha : DifferentiableAt ℝ a (transverse n z)) (hmin : ∀ y, 2 ≤ a y)
    (hz : a (transverse n z) = 2) : gradient (logarithmicRatio a) z = 0 := by
  have hm : IsLocalMin a (transverse n z) := Eventually.of_forall fun y => by rw [hz]; exact hmin y
  have hd : fderiv ℝ a (transverse n z) = 0 := hm.fderiv_eq_zero
  apply ext_inner_right ℝ
  intro v
  rw [logarithmicRatio_directional ha v, hz, hd]
  simp

end HotSpots.CoreProduct
