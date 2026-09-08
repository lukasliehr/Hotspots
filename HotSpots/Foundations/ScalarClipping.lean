import HotSpots.Foundations.SmoothGradient

/-! The actual scalar clipping map and excess, including the semigroup identity.
Blueprint: `def:scalar`, `lem:clipping`.
-/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace HotSpots.Clipping

/-- Affine interpolation with clipping to [-1,1]; the three formulas below
identify it with the piecewise definition in the paper. -/
def scalar (a r : ℝ) : ℝ := a * r + (1 - a) * max (-1) (min r 1)

def excess (r : ℝ) : ℝ := max (|r| - 1) 0 ^ 2

theorem scalar_left (a : ℝ) {r : ℝ} (hr : r ≤ -1) : scalar a r = a * r + a - 1 := by
  unfold scalar
  rw [min_eq_left (by linarith), max_eq_left hr]
  ring

theorem scalar_middle (a : ℝ) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) : scalar a r = r := by
  unfold scalar
  rw [min_eq_left hr.2, max_eq_right hr.1]
  ring

theorem scalar_right (a : ℝ) {r : ℝ} (hr : 1 ≤ r) : scalar a r = a * r + 1 - a := by
  unfold scalar
  rw [min_eq_right hr, max_eq_right (by norm_num)]
  ring

theorem scalar_piecewise (a r : ℝ) : scalar a r =
    if r < -1 then a * r + a - 1 else if r ≤ 1 then r else a * r + 1 - a := by
  split_ifs with h₁ h₂
  · exact scalar_left a h₁.le
  · exact scalar_middle a ⟨le_of_not_gt h₁, h₂⟩
  · exact scalar_right a (le_of_not_ge h₂)

@[simp] theorem scalar_zero (a : ℝ) : scalar a 0 = 0 := scalar_middle a (by constructor <;> norm_num)

theorem abs_scalar {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    |scalar a r| = min |r| 1 + a * max (|r| - 1) 0 := by
  by_cases hl : r ≤ -1
  · rw [scalar_left a hl]
    have hm := mul_nonpos_of_nonneg_of_nonpos ha (show r + 1 ≤ 0 by linarith)
    rw [abs_of_nonpos (by nlinarith : a * r + a - 1 ≤ 0), abs_of_nonpos (by linarith : r ≤ 0),
      min_eq_right (by linarith : 1 ≤ -r), max_eq_left (by linarith : 0 ≤ -r - 1)]
    ring
  · by_cases hr : 1 ≤ r
    · rw [scalar_right a hr]
      have hm := mul_nonneg ha (show 0 ≤ r - 1 by linarith)
      rw [abs_of_nonneg (by nlinarith : 0 ≤ a * r + 1 - a), abs_of_nonneg (by linarith : 0 ≤ r),
        min_eq_right hr, max_eq_left (by linarith : 0 ≤ r - 1)]
      ring
    · have hm : r ∈ Icc (-1 : ℝ) 1 := ⟨le_of_not_ge hl, le_of_not_ge hr⟩
      have habs : |r| ≤ 1 := abs_le.mpr hm
      rw [scalar_middle a hm, min_eq_left habs, max_eq_right (sub_nonpos.mpr habs)]
      ring

theorem abs_bounds {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    a * |r| ≤ |scalar a r| ∧ |scalar a r| ≤ |r| := by
  rw [abs_scalar ha.1]
  by_cases hr : |r| ≤ 1
  · rw [min_eq_left hr, max_eq_right (sub_nonpos.mpr hr)]
    have h := mul_le_mul_of_nonneg_right ha.2 (abs_nonneg r)
    constructor <;> nlinarith
  · have hr' : 0 ≤ |r| - 1 := by linarith
    rw [min_eq_right (le_of_not_ge hr), max_eq_left hr']
    have h := mul_le_mul_of_nonneg_right ha.2 hr'
    constructor <;> nlinarith [ha.2]

theorem lipschitz {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : LipschitzWith 1 (scalar a) := by
  have hclip : LipschitzWith 1 (fun r : ℝ => max (-1) (min r 1)) :=
    (LipschitzWith.id.min_const 1).const_max (-1)
  apply LipschitzWith.of_dist_le_mul
  intro r s
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have he : scalar a r - scalar a s = a * (r - s) +
      (1 - a) * (max (-1) (min r 1) - max (-1) (min s 1)) := by unfold scalar; ring
  have hclip' : |max (-1) (min r 1) - max (-1) (min s 1)| ≤ |r - s| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hclip.dist_le_mul r s
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [he]
  calc
    _ ≤ |a * (r - s)| + |(1 - a) * (max (-1) (min r 1) - max (-1) (min s 1))| := abs_add_le _ _
    _ = a * |r - s| + (1 - a) * |max (-1) (min r 1) - max (-1) (min s 1)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hb]
    _ ≤ a * |r - s| + (1 - a) * |r - s| :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hclip' hb)
    _ = |r - s| := by ring

theorem abs_sub_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (r s : ℝ) :
    |scalar a r - scalar a s| ≤ |r - s| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (lipschitz ha).dist_le_mul r s

theorem excess_scalar {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    excess (scalar a r) = a ^ 2 * excess r := by
  unfold excess
  rw [abs_scalar ha]
  by_cases hr : |r| ≤ 1
  · rw [min_eq_left hr, max_eq_right (sub_nonpos.mpr hr)]
    simp [max_eq_right (sub_nonpos.mpr hr)]
  · have hr' : 0 ≤ |r| - 1 := by linarith
    rw [min_eq_right (le_of_not_ge hr), max_eq_left hr']
    have he : 1 + a * (|r| - 1) - 1 = a * (|r| - 1) := by ring
    rw [he, max_eq_left (mul_nonneg ha hr')]
    ring

theorem scalar_comp {a b : ℝ} (hb : 0 ≤ b)
    (r : ℝ) : scalar a (scalar b r) = scalar (a * b) r := by
  by_cases hl : r ≤ -1
  · have hbr : scalar b r ≤ -1 := by
      rw [scalar_left b hl]
      have h := mul_nonpos_of_nonneg_of_nonpos hb (show r + 1 ≤ 0 by linarith)
      nlinarith
    rw [scalar_left a hbr, scalar_left b hl, scalar_left (a * b) hl]
    ring
  · by_cases hr : 1 ≤ r
    · have hbr : 1 ≤ scalar b r := by
        rw [scalar_right b hr]
        have h := mul_nonneg hb (show 0 ≤ r - 1 by linarith)
        nlinarith
      rw [scalar_right a hbr, scalar_right b hr, scalar_right (a * b) hr]
      ring
    · have hm : r ∈ Icc (-1 : ℝ) 1 := ⟨le_of_not_ge hl, le_of_not_ge hr⟩
      rw [scalar_middle b hm, scalar_middle a hm, scalar_middle (a * b) hm]

end HotSpots.Clipping
