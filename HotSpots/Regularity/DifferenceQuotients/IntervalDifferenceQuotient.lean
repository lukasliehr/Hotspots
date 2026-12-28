import HotSpots.Sobolev.Interval.IntervalBounds

/-! The absolutely continuous line identity for both signs of the increment. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.RealLine
variable {A : ℝ} {f g : ℝ → ℝ}

theorem ac_sub_eq_intervalIntegral (hA : 0 ≤ A)
    (hf : AbsolutelyContinuousOnInterval f 0 A)
    (hd : deriv f =ᵐ[volume.restrict (Ioo 0 A)] g)
    {x y : ℝ} (hx : x ∈ Icc 0 A) (hy : y ∈ Icc 0 A) :
    f y - f x = ∫ t in x..y, g t := by
  rcases le_total x y with hxy | hyx
  · rw [ac_sub_eq_integral hA hf hd hx hy hxy, intervalIntegral.integral_of_le hxy,
      restrict_Ioo_eq_restrict_Ioc]
  · have he := ac_sub_eq_integral hA hf hd hy hx hyx
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hyx,
      ← restrict_Ioo_eq_restrict_Ioc]
    linarith only [he]

theorem ac_difference_average (hA : 0 ≤ A)
    (hf : AbsolutelyContinuousOnInterval f 0 A)
    (hd : deriv f =ᵐ[volume.restrict (Ioo 0 A)] g)
    {x h : ℝ} (hh : h ≠ 0) (hx : x ∈ Icc 0 A) (hxh : x + h ∈ Icc 0 A) :
    (f (x + h) - f x) / h = ∫ θ in (0 : ℝ)..1, g (x + θ * h) := by
  rw [ac_sub_eq_intervalIntegral hA hf hd hx hxh]
  have he := intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := 1) g hh x
  simpa only [mul_zero, add_zero, mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm] using he.symm

end HotSpots.RealLine
