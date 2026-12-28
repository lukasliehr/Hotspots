import HotSpots.Core.Normalization.CoreProductLogarithmicGradient
import HotSpots.Core.ProductMixing.ProductCylinderEigenidentity

/-! Nonnegative axial derivatives leave only the small transverse error in the core drift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace HotSpots.CoreProduct
open Cylinder

theorem logarithmic_drift_lower {n : ℕ} {a : Space n → ℝ} {z v : Space (n + 1)} {A K M : ℝ}
    (ha : DifferentiableAt ℝ a (transverse n z)) (hx : axial n z ∈ Icc 0 A)
    (hbase : 2 ≤ a (transverse n z)) (hK : ‖gradient a (transverse n z)‖ ≤ K)
    (hax : 0 ≤ axial n v) (htr : ‖transverse n v‖ ≤ M) :
    -(A * K * M) ≤ inner ℝ v (gradient (logarithmicRatio a) z) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans htr
  have hinner : -(K * M) ≤ inner ℝ (gradient a (transverse n z)) (transverse n v) :=
    (abs_le.mp ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hK htr (norm_nonneg _) hK0))).1
  have hbound := mul_le_mul_of_nonneg_left hinner hx.1
  have hxbound := mul_le_mul_of_nonneg_right hx.2 (mul_nonneg hK0 hM0)
  have hpositive := mul_nonneg (sub_nonneg.mpr hbase) hax
  have he : inner ℝ v (gradient (logarithmicRatio a) z) =
      (a (transverse n z) - 2) * axial n v +
        axial n z * inner ℝ (gradient a (transverse n z)) (transverse n v) := by
    calc
      _ = inner ℝ (gradient (logarithmicRatio a) z) v := real_inner_comm _ _
      _ = _ := by rw [logarithmicRatio_directional ha, inner_gradient_left]
  rw [he]
  nlinarith

theorem separated_drift_lower {n : ℕ} {a : Space n → ℝ} {z : Space (n + 1)} {G : Space n}
    {s q A K L : ℝ} {g : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a (transverse n z)) (hx : axial n z ∈ Icc 0 A)
    (hbase : 2 ≤ a (transverse n z)) (hK : ‖gradient a (transverse n z)‖ ≤ K)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hg : 0 ≤ g (axial n z)) (hG : ‖G‖ ≤ L) :
    -(A * K * (s * L)) ≤ inner ℝ (s • transverseLift n G + q • axialGradient n g z)
      (gradient (logarithmicRatio a) z) := by
  have hax : axial n (transverseLift n G) = 0 := by
    change (coordinate n (point n (0, G))).1 = 0
    simp
  have htr : transverse n (transverseLift n G) = G := by
    change (coordinate n (point n (0, G))).2 = G
    simp
  apply logarithmic_drift_lower ha hx hbase hK
  · simp only [map_add, map_smul, hax, smul_zero, mul_zero, zero_add, ProductCylinderWeight.axial_axialGradient, smul_eq_mul]
    exact mul_nonneg hq hg
  · simp only [map_add, map_smul, htr, ProductCylinderWeight.transverse_axialGradient, smul_zero, add_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hG hs

end HotSpots.CoreProduct
