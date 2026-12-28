import HotSpots.Barrel.HeatLift.BarrelRadialTime

/-! Uniform pointwise size of the exact heat residual, with a constant
independent of the fiber dimension and of the comparison eigenvalue. -/
noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Barrel

theorem radial_residual_bound {p : ℕ} (hp : 0 < p) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) {w : Space p} (hw : ‖w‖ ^ 2 ≤ 2 * T * p)
    (lam lamp : ℝ) {f a : ℝ} (hf : ‖f‖ ≤ C) (ha : ‖a‖ ≤ C) :
    ‖(lam-lamp) * f - ‖w‖ ^ 2 / (p : ℝ) ^ 2 * a‖ ≤
      (C * (1 + 2 * T)) * (|lamp-lam| + (p : ℝ)⁻¹) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hcoef : ‖w‖ ^ 2 / (p : ℝ) ^ 2 ≤ 2 * T * (p : ℝ)⁻¹ := by
    apply (div_le_iff₀ (sq_pos_of_pos hp')).mpr
    calc
      ‖w‖ ^ 2 ≤ 2 * T * p := hw
      _ = 2 * T * (p : ℝ)⁻¹ * (p : ℝ) ^ 2 := by field_simp
  have hnorm : ‖(lam-lamp) * f - ‖w‖ ^ 2 / (p : ℝ) ^ 2 * a‖ ≤
      |lamp-lam| * C + (2 * T * (p : ℝ)⁻¹) * C := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_sub_comm lam lamp,
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact add_le_add (mul_le_mul_of_nonneg_left hf (abs_nonneg _))
      (mul_le_mul hcoef ha (norm_nonneg _) (by positivity))
  apply hnorm.trans
  have h1 : 0 ≤ C * (2*T) * |lamp-lam| := by positivity
  have h2 : 0 ≤ C * (p : ℝ)⁻¹ := by positivity
  nlinarith

end HotSpots.Barrel
