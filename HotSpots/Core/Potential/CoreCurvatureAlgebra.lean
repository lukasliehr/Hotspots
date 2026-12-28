import HotSpots.Core.Potential.CorePotentialCurves

/-! The square-completion estimate behind convexity of the actual core. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.CorePotential

theorem curvature_nonneg {ε z p q k l d r α : ℝ}
    (hε : |ε| ≤ 1) (hz : |z| ≤ 5) (_hk : 0 ≤ k) (hl : 0 ≤ l) (_hr : 0 ≤ r)
    (hp : |p| ≤ k * r) (hq : |q| ≤ l * r ^ 2)
    (hsmall : 5 * l ≤ 1) (hd : k ^ 2 ≤ 2 * d) :
    0 ≤ ε * (q * z + 2 * p * α) + 2 * d * α ^ 2 + 2 * r ^ 2 := by
  have hb : |ε * (q * z + 2 * p * α)| ≤ 5 * l * r ^ 2 + 2 * k * r * |α| := by
    calc
      _ = |ε| * |q * z + 2 * p * α| := abs_mul _ _
      _ ≤ |q * z + 2 * p * α| := mul_le_of_le_one_left (abs_nonneg _) hε
      _ ≤ |q| * |z| + 2 * |p| * |α| := by
        simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using abs_add_le (q * z) (2 * p * α)
      _ ≤ (l * r ^ 2) * 5 + 2 * (k * r) * |α| := by
        exact add_le_add
          (mul_le_mul hq hz (abs_nonneg z) (mul_nonneg hl (sq_nonneg r)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (abs_nonneg α))
      _ = _ := by ring
  have hb' := (neg_abs_le (ε * (q * z + 2 * p * α)))
  have hs := mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)
  have hd' := mul_le_mul_of_nonneg_right hd (sq_nonneg α)
  have hsq := sq_nonneg (r - k * |α|)
  have habs : |α| ^ 2 = α ^ 2 := sq_abs α
  nlinarith

theorem scaled_curvature_conditions {n : ℕ} (hn : 0 < n) {K₁ K₂ D : ℝ}
    (hD : K₁ ^ 2 / 2 ≤ D) (hN : 5 * K₂ ≤ (n : ℝ)) :
    5 * (K₂ / n) ≤ 1 ∧ (K₁ / Real.sqrt n) ^ 2 ≤ 2 * (D / n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · rw [← mul_div_assoc]
    exact (div_le_one hnR).mpr hN
  · rw [div_pow, Real.sq_sqrt hnR.le]
    have h : K₁ ^ 2 / n ≤ (2 * D) / n :=
      div_le_div_of_nonneg_right (by linarith) hnR.le
    simpa only [mul_div_assoc] using h

end HotSpots.CorePotential
