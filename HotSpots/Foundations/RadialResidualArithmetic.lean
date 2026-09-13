import HotSpots.Foundations.RadialProjectionLaplacian

/-! Dimension-uniform arithmetic bound for the exact spherical pullback residual. -/
noncomputable section
set_option autoImplicit false
open Set
namespace HotSpots.RadialProjection

theorem residual_numeric_bound {n : ℕ} (hn : 0 < n) {R r B G H a v h : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hRn : R ^ 2 = 4 * (n : ℝ))
    (hrlow : R / 4 ≤ r) (hrup : r ≤ R)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (ha : |a| ≤ B) (hv : |v| ≤ G / R) (hh : |h| ≤ H / R ^ 2) :
    |(1 - (R / r) ^ 2) * (a - R / 4 * v) + (R / r) ^ 2 * h - R / r ^ 2 * v| ≤
      (4 * B + 5 * G + 4 * H) * (1 + R ^ 2 - r ^ 2) / n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsq : R ^ 2 ≤ 16 * r ^ 2 := by
    have ht : R ≤ 4 * r := by linarith
    have hs := (sq_le_sq₀ hR.le (by positivity : 0 ≤ 4 * r)).mpr ht
    nlinarith
  have hdef : 0 ≤ R ^ 2 - r ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hr.le hR.le).mpr hrup)
  have hratio : (R / r) ^ 2 ≤ 16 := by
    rw [div_pow]
    exact (div_le_iff₀ hr2).mpr hsq
  have hinv : (r ^ 2)⁻¹ ≤ 4 / n := by
    apply (le_div_iff₀ hn').mpr
    calc
      (r ^ 2)⁻¹ * n = (n : ℝ) / r ^ 2 := by ring
      _ ≤ 4 := (div_le_iff₀ hr2).mpr (by nlinarith [hsq])
  have hratio1 : 1 ≤ (R / r) ^ 2 := by
    rw [div_pow]
    apply (le_div_iff₀ hr2).mpr
    nlinarith
  have hfactor : |1 - (R / r) ^ 2| ≤ (R ^ 2 - r ^ 2) * (4 / n) := by
    have heq : |1 - (R / r) ^ 2| = (R ^ 2 - r ^ 2) * (r ^ 2)⁻¹ := by
      rw [abs_of_nonpos (by linarith : 1 - (R / r) ^ 2 ≤ 0)]
      field_simp
      <;> ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinv hdef
  have hrad : R / 4 * |v| ≤ G / 4 := by
    calc
      _ ≤ R / 4 * (G / R) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by field_simp
  have hdrift : |a - R / 4 * v| ≤ B + G / 4 := by
    calc
      _ ≤ |a| + |R / 4 * v| := abs_sub _ _
      _ ≤ B + G / 4 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R / 4)]
        exact add_le_add ha hrad
  have hterm1 : |(1 - (R / r) ^ 2) * (a - R / 4 * v)| ≤
      ((4 * B + G) * (R ^ 2 - r ^ 2)) / n := by
    rw [abs_mul]
    calc
      _ ≤ ((R ^ 2 - r ^ 2) * (4 / n)) * (B + G / 4) :=
        mul_le_mul hfactor hdrift (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hterm2 : |(R / r) ^ 2 * h| ≤ 4 * H / n := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ 16 * (H / R ^ 2) := mul_le_mul hratio hh (abs_nonneg _) (by norm_num)
      _ = _ := by rw [hRn]; ring
  have hterm3 : |R / r ^ 2 * v| ≤ 4 * G / n := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R / r ^ 2)]
    calc
      _ ≤ R / r ^ 2 * (G / R) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = G * (r ^ 2)⁻¹ := by field_simp
      _ ≤ G * (4 / n) := mul_le_mul_of_nonneg_left hinv hG
      _ = _ := by ring
  calc
    _ ≤ |(1 - (R / r) ^ 2) * (a - R / 4 * v)| + |(R / r) ^ 2 * h| + |R / r ^ 2 * v| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((4 * B + G) * (R ^ 2 - r ^ 2)) / n + 4 * H / n + 4 * G / n :=
      add_le_add (add_le_add hterm1 hterm2) hterm3
    _ ≤ _ := by
      rw [← add_div, ← add_div]
      apply (div_le_div_iff_of_pos_right hn').mpr
      nlinarith [mul_nonneg hG hdef, mul_nonneg hH hdef]

end HotSpots.RadialProjection
