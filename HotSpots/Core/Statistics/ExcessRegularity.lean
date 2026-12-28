import HotSpots.Core.Statistics.PositiveSquare
import Mathlib.Analysis.Convex.Deriv

/-! C¹ regularity, convexity and the sharp derivative bounds of the actual excess. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff

namespace HotSpots.Clipping

theorem excess_eq_positiveSquare (r : ℝ) :
    excess r = positiveSquare (r - 1) + positiveSquare (-r - 1) := by
  by_cases hr : 0 ≤ r
  · simp [excess, positiveSquare, abs_of_nonneg hr,
      max_eq_right (show -r - 1 ≤ 0 by linarith)]
  · simp [excess, positiveSquare, abs_of_nonpos (le_of_not_ge hr),
      max_eq_right (show r - 1 ≤ 0 by linarith)]

def excessSlope (r : ℝ) : ℝ := 2 * (r - scalar 0 r)

theorem excessSlope_left {r : ℝ} (hr : r ≤ -1) : excessSlope r = 2 * (r + 1) := by
  simp [excessSlope, scalar_left 0 hr]

theorem excessSlope_middle {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) : excessSlope r = 0 := by
  simp [excessSlope, scalar_middle 0 hr]

theorem excessSlope_right {r : ℝ} (hr : 1 ≤ r) : excessSlope r = 2 * (r - 1) := by
  simp [excessSlope, scalar_right 0 hr]

theorem excessSlope_eq (r : ℝ) : excessSlope r =
    2 * max (r - 1) 0 - 2 * max (-r - 1) 0 := by
  by_cases hl : r ≤ -1
  · rw [excessSlope_left hl, max_eq_right (by linarith : r - 1 ≤ 0),
      max_eq_left (by linarith : 0 ≤ -r - 1)]
    ring
  · by_cases hr : 1 ≤ r
    · rw [excessSlope_right hr, max_eq_left (by linarith : 0 ≤ r - 1),
        max_eq_right (by linarith : -r - 1 ≤ 0)]
      ring
    · rw [excessSlope_middle ⟨le_of_not_ge hl, le_of_not_ge hr⟩,
        max_eq_right (by linarith : r - 1 ≤ 0), max_eq_right (by linarith : -r - 1 ≤ 0)]
      ring

theorem excess_hasDerivAt (x : ℝ) : HasDerivAt excess (excessSlope x) x := by
  have hp : HasDerivAt (fun r : ℝ => positiveSquare (r - 1)) (2 * max (x - 1) 0) x := by
    simpa [Function.comp_def] using (positiveSquare_hasDerivAt (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
  have hm : HasDerivAt (fun r : ℝ => positiveSquare (-r - 1)) (- (2 * max (-x - 1) 0)) x := by
    simpa [Function.comp_def] using (positiveSquare_hasDerivAt (-x - 1)).comp x ((hasDerivAt_id x).neg.sub_const 1)
  rw [show excess = (fun r => positiveSquare (r - 1) + positiveSquare (-r - 1)) from
    funext excess_eq_positiveSquare, excessSlope_eq]
  simpa only [sub_eq_add_neg] using hp.fun_add hm

theorem excess_deriv : deriv excess = excessSlope := funext fun x => (excess_hasDerivAt x).deriv

theorem excess_contDiff : ContDiff ℝ 1 excess := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (excess_hasDerivAt x).differentiableAt, ?_⟩
  rw [excess_deriv]
  exact continuous_const.mul (continuous_id.sub (lipschitz (a := 0) (by constructor <;> norm_num)).continuous)

theorem excessSlope_increment {r s : ℝ} (hrs : r ≤ s) :
    0 ≤ excessSlope s - excessSlope r ∧ excessSlope s - excessSlope r ≤ 2 * (s - r) := by
  have hm : scalar 0 r ≤ scalar 0 s := by
    simp only [scalar, zero_mul, sub_zero, one_mul, zero_add]
    exact max_le_max_left _ (min_le_min_right _ hrs)
  have hL := abs_sub_le (a := 0) (by constructor <;> norm_num) s r
  rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hrs)] at hL
  unfold excessSlope
  constructor <;> linarith

theorem excessSlope_monotone : Monotone excessSlope := by
  intro r s hrs
  linarith [(excessSlope_increment hrs).1]

theorem excessSlope_lipschitz : LipschitzWith 2 excessSlope := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  rcases le_total r s with hrs | hsr
  · have h := excessSlope_increment hrs
    rw [abs_of_nonpos (by linarith : excessSlope r - excessSlope s ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr hrs)]
    linarith [h.2]
  · have h := excessSlope_increment hsr
    rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact h.2

theorem excess_deriv_lipschitz : LipschitzWith 2 (deriv excess) := by
  rw [excess_deriv]
  exact excessSlope_lipschitz

theorem excess_deriv_bound (r : ℝ) : |deriv excess r| ≤ 2 * |r| := by
  have h := excessSlope_lipschitz.dist_le_mul r 0
  simpa only [excess_deriv, Real.dist_eq, excessSlope, scalar_zero, sub_zero,
    mul_zero, NNReal.coe_ofNat] using h

theorem excess_convex : ConvexOn ℝ univ excess := by
  apply Monotone.convexOn_univ_of_deriv (fun x => (excess_hasDerivAt x).differentiableAt)
  rw [excess_deriv]
  exact excessSlope_monotone

theorem excess_second_left {x : ℝ} (hx : x < -1) : HasDerivAt (deriv excess) 2 x := by
  rw [excess_deriv]
  have h : HasDerivAt (fun r : ℝ => 2 * (r + 1)) 2 x := by
    simpa using ((hasDerivAt_id x).add_const 1).const_mul 2
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.mono (Iio_mem_nhds hx) fun r hr => excessSlope_left hr.le

theorem excess_second_middle {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv excess) 0 x := by
  rw [excess_deriv]
  apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
  exact Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun r hr => excessSlope_middle ⟨hr.1.le, hr.2.le⟩

theorem excess_second_right {x : ℝ} (hx : 1 < x) : HasDerivAt (deriv excess) 2 x := by
  rw [excess_deriv]
  have h : HasDerivAt (fun r : ℝ => 2 * (r - 1)) 2 x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.mono (Ioi_mem_nhds hx) fun r hr => excessSlope_right hr.le

end HotSpots.Clipping
