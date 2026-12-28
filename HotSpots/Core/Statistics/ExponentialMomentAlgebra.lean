import HotSpots.Definitions
import Mathlib.Probability.Moments.Basic

/-! Elementary uniform exponential bounds used for the centered-moment estimate. -/

noncomputable section
set_option autoImplicit false
open Real

namespace HotSpots.ExponentialMoment

theorem exp_taylor_bound (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
  have he : Complex.exp (u : ℂ) - ∑ m ∈ Finset.range 2, (u : ℂ) ^ m / m.factorial =
      ((Real.exp u - (1 + u) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Complex.ofReal_exp]
  rw [he] at h
  norm_cast at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  have hl := le_abs_self (Real.exp u - (1 + u))
  linarith

theorem square_exp_half_bound {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    r ^ 2 * Real.exp (a * r / 2) ≤ (8 / a ^ 2) * Real.exp (a * r) := by
  have h := Real.pow_div_factorial_le_exp (a * r / 2) (by positivity : 0 ≤ a * r / 2) 2
  norm_num at h
  have h₁ : r ^ 2 ≤ (8 / a ^ 2) * Real.exp (a * r / 2) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (a * r / 2)).le
  have he : Real.exp (a * r / 2) * Real.exp (a * r / 2) = Real.exp (a * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [mul_assoc, he] using h₂

def remainderConstant (a c : ℝ) : ℝ :=
  2 * Real.exp (a * c / 2) * (8 / a ^ 2 + c ^ 2)

theorem remainderConstant_pos {a c : ℝ} (ha : 0 < a) : 0 < remainderConstant a c := by
  unfold remainderConstant
  positivity

theorem centered_remainder_bound {a c x z : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hz : |z| ≤ |x| + c) :
    z ^ 2 * Real.exp (a / 2 * |z|) ≤ remainderConstant a c * Real.exp (a * |x|) := by
  have hzsq : z ^ 2 ≤ 2 * (|x| ^ 2 + c ^ 2) := by
    have hs := (sq_le_sq₀ (abs_nonneg z) (add_nonneg (abs_nonneg x) hc)).mpr hz
    rw [sq_abs] at hs
    nlinarith [sq_nonneg (|x| - c)]
  have hexp : Real.exp (a / 2 * |z|) ≤ Real.exp (a * c / 2) * Real.exp (a * |x| / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hxexp : Real.exp (a * |x| / 2) ≤ Real.exp (a * |x|) := by
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg x]
  have hb := square_exp_half_bound ha (abs_nonneg x)
  calc
    _ ≤ 2 * (|x| ^ 2 + c ^ 2) * (Real.exp (a * c / 2) * Real.exp (a * |x| / 2)) :=
      mul_le_mul hzsq hexp (Real.exp_pos _).le (by positivity)
    _ = 2 * Real.exp (a * c / 2) *
        (|x| ^ 2 * Real.exp (a * |x| / 2) + c ^ 2 * Real.exp (a * |x| / 2)) := by ring
    _ ≤ 2 * Real.exp (a * c / 2) *
        ((8 / a ^ 2) * Real.exp (a * |x|) + c ^ 2 * Real.exp (a * |x|)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hb (mul_le_mul_of_nonneg_left hxexp (sq_nonneg c))) (by positivity)
    _ = _ := by unfold remainderConstant; ring

end HotSpots.ExponentialMoment
