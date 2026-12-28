import HotSpots.Regularity.BoundaryH2.RawWeakDifference
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Exact shifted-coefficient expansion and the scalar absorption step in
the boundary difference-quotient energy estimate. -/
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace

namespace HotSpots.EllipticDifference
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem energy_expansion (A : E →L[ℝ] E) (z b e : E) (η q : ℝ) :
    inner ℝ (A z + b) (η ^ 2 • z + (2 * η * q) • e) =
      inner ℝ (A (η • z)) (η • z) +
      inner ℝ (A (η • z)) ((2 * q) • e) +
      inner ℝ (η • b) (η • z) + inner ℝ (η • b) ((2 * q) • e) := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, map_smul]
  ring

theorem cross_bound (A : E →L[ℝ] E) (z b e : E) :
    |inner ℝ (A z) e + inner ℝ b z + inner ℝ b e| ≤
      ‖A‖ * ‖z‖ * ‖e‖ + ‖b‖ * ‖z‖ + ‖b‖ * ‖e‖ := by
  have hA : |inner ℝ (A z) e| ≤ ‖A‖ * ‖z‖ * ‖e‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm z) (norm_nonneg e))
  have h₁ := abs_add_le (inner ℝ (A z) e) (inner ℝ b z)
  have h₂ := abs_add_le (inner ℝ (A z) e + inner ℝ b z) (inner ℝ b e)
  have h₃ := abs_real_inner_le_norm b z
  have h₄ := abs_real_inner_le_norm b e
  linarith

theorem energy_lower_bound (A : E →L[ℝ] E) {κ : ℝ}
    (hκ : ∀ z : E, κ * ‖z‖ ^ 2 ≤ inner ℝ (A z) z) (z b e : E) :
    κ * ‖z‖ ^ 2 ≤ inner ℝ (A z + b) (z + e) +
      (‖A‖ * ‖z‖ * ‖e‖ + ‖b‖ * ‖z‖ + ‖b‖ * ‖e‖) := by
  have hc := neg_abs_le (inner ℝ (A z) e + inner ℝ b z + inner ℝ b e)
  have hb := cross_bound A z b e
  have hp := hκ z
  simp only [inner_add_left, inner_add_right]
  linarith

theorem absorb {κ a b X M : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : 0 ≤ X) (hM : 0 ≤ M) (he : κ * X ^ 2 ≤ a * M * X + b * M ^ 2) :
    X ≤ (1 + (a + b) / κ) * M := by
  by_cases hsmall : X ≤ M
  · apply hsmall.trans
    have hp : 0 ≤ (a + b) / κ := div_nonneg (add_nonneg ha hb) hκ.le
    nlinarith
  · have hMX : M < X := lt_of_not_ge hsmall
    have hXX : 0 < X := lt_of_le_of_lt hM hMX
    have hs : κ * X ^ 2 ≤ (a + b) * M * X := by
      nlinarith [mul_nonneg hb (show 0 ≤ M * (X - M) by positivity)]
    have hlin : κ * X ≤ (a + b) * M := by nlinarith
    have hid : κ * ((a + b) / κ) = a + b := by field_simp
    nlinarith [mul_nonneg hκ.le hM]

theorem data_energy_absorb {κ C₀ C₁ B U F H X : ℝ}
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B)
    (hU : 0 ≤ U) (hF : 0 ≤ F) (hH : 0 ≤ H) (hX : 0 ≤ X)
    (he : κ * X ^ 2 ≤ (F + H) * (X + 2 * B * U) + C₀ * X * (2 * B * U) +
      (C₁ * U) * X + (C₁ * U) * (2 * B * U)) :
    X ≤ (1 + ((1 + 2 * C₀ * B + C₁) + (2 * B + 2 * C₁ * B)) / κ) * (U + F + H) := by
  let M := U + F + H
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hUM : U ≤ M := by dsimp [M]; linarith
  have hFM : F + H ≤ M := by dsimp [M]; linarith
  have hm : κ * X ^ 2 ≤ M * (X + 2 * B * M) + C₀ * X * (2 * B * M) +
      (C₁ * M) * X + (C₁ * M) * (2 * B * M) := by
    apply he.trans
    gcongr
  have hquad : κ * X ^ 2 ≤ (1 + 2 * C₀ * B + C₁) * M * X + (2 * B + 2 * C₁ * B) * M ^ 2 := by
    convert hm using 1 <;> ring
  exact absorb hκ (by positivity) (by positivity) hX hM hquad

end HotSpots.EllipticDifference
