import HotSpots.Wings.Geometry.QuadraticPerspective
import HotSpots.Wings.Geometry.WingRadialData

/-! The actual axial height beyond the core, including regularity of its square. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.Wing

def height (x : ℝ) : ℝ := max (|x| - 4) 0

theorem height_nonneg (x : ℝ) : 0 ≤ height x := le_max_right _ _

theorem height_neg (x : ℝ) : height (-x) = height x := by simp only [height, abs_neg]

theorem height_zero {x : ℝ} (hx : |x| ≤ 4) : height x = 0 := max_eq_right (sub_nonpos.mpr hx)

theorem height_right {z : ℝ} (hz : 0 ≤ z) : height (4 + z) = z := by
  simp only [height, abs_of_nonneg (by linarith : 0 ≤ 4 + z), add_sub_cancel_left, max_eq_left hz]

theorem height_left {z : ℝ} (hz : 0 ≤ z) : height (-4 - z) = z := by
  rw [show -4 - z = -(4 + z) by ring, height_neg, height_right hz]

theorem height_lipschitz : LipschitzWith 1 height := by
  have h : LipschitzWith 1 (fun x : ℝ => |x|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  have hsub : LipschitzWith 1 (fun x : ℝ => |x| - 4) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using h.dist_le_mul x y
  exact hsub.max_const 0

theorem height_convex : ConvexOn ℝ univ height := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)
  have hx := mul_le_mul_of_nonneg_left (le_max_left (|x| - 4) 0) ha
  have hy := mul_le_mul_of_nonneg_left (le_max_left (|y| - 4) 0) hb
  change max (|a * x + b * y| - 4) 0 ≤ a * height x + b * height y
  apply max_le
  · change a * (|x| - 4) ≤ a * height x at hx
    change b * (|y| - 4) ≤ b * height y at hy
    nlinarith
  · exact add_nonneg (mul_nonneg ha (height_nonneg x)) (mul_nonneg hb (height_nonneg y))

theorem height_sq (x : ℝ) : height x ^ 2 = positiveSquare (x - 4) + positiveSquare (-x - 4) := by
  by_cases hx : 0 ≤ x
  · simp [height, positiveSquare, abs_of_nonneg hx, max_eq_right (show -x - 4 ≤ 0 by linarith)]
  · simp [height, positiveSquare, abs_of_nonpos (le_of_not_ge hx),
      max_eq_right (show x - 4 ≤ 0 by linarith)]

theorem height_sq_contDiff : ContDiff ℝ 1 (fun x : ℝ => height x ^ 2) := by
  have h₁ := positiveSquare_contDiff.comp (contDiff_id.sub contDiff_const : ContDiff ℝ 1 (fun x : ℝ => x - 4))
  have h₂ := positiveSquare_contDiff.comp (contDiff_id.neg.sub contDiff_const : ContDiff ℝ 1 (fun x : ℝ => -x - 4))
  simpa only [Function.comp_def, id_eq, ← height_sq] using h₁.add h₂

end HotSpots.Wing
