import HotSpots.Wings.Geometry.WingGeometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The scalar Gaussian tail bound used for actual wing mass. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Wing

def gaussianKernel (ell z : ℝ) : ℝ := Real.exp (-(ell / 2) * z ^ 2)

theorem gaussianKernel_integrable {ell : ℝ} (hell : 0 < ell) : Integrable (gaussianKernel ell) :=
  integrable_exp_neg_mul_sq (div_pos hell (by norm_num))

theorem gaussianKernel_integral {ell : ℝ} (_hell : 0 < ell) :
    (∫ z, gaussianKernel ell z) = Real.sqrt (2 * Real.pi) / Real.sqrt ell := by
  change (∫ z : ℝ, Real.exp (-(ell / 2) * z ^ 2)) = _
  rw [integral_gaussian]
  have he : Real.pi / (ell / 2) = (2 * Real.pi) / ell := by ring
  rw [he, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]

theorem gaussianKernel_integral_bound {ell : ℝ} (hell : 0 < ell) :
    (∫ z, gaussianKernel ell z) ≤ 3 / Real.sqrt ell := by
  rw [gaussianKernel_integral hell]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg ell)
  apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3)).mpr
  linarith [Real.pi_lt_four]

theorem gaussian_shift_majorant {ell r a z : ℝ} (hell : 0 < ell) (hr : 0 < r)
    (hr1 : r ≤ 1) (ha : 0 ≤ a) (haz : a ≤ z) :
    Real.exp (-ell * z ^ 2 / (2 * r)) ≤
      Real.exp (-ell * a ^ 2 / (2 * r)) * gaussianKernel ell (z - a) := by
  have hsq : a ^ 2 + r * (z - a) ^ 2 ≤ z ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hr1 (sq_nonneg (z - a))
    nlinarith
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hell.le) (by positivity : 0 ≤ 2 * r)
  have he : ell * (a ^ 2 + r * (z - a) ^ 2) / (2 * r) =
      ell * a ^ 2 / (2 * r) + (ell / 2) * (z - a) ^ 2 := by
    field_simp
  rw [he] at h
  rw [gaussianKernel, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [neg_mul, neg_div]
  linarith

theorem gaussian_tail_bound {ell r a L : ℝ} (hell : 0 < ell) (hr : 0 < r)
    (hr1 : r ≤ 1) (ha : 0 ≤ a) :
    (∫ z in Ioo a L, Real.exp (-ell * z ^ 2 / (2 * r))) ≤
      (3 / Real.sqrt ell) * Real.exp (-ell * a ^ 2 / (2 * r)) := by
  have hi : Integrable (fun z : ℝ => Real.exp (-ell * z ^ 2 / (2 * r))) := by
    simpa only [neg_mul, neg_div, div_mul_eq_mul_div] using
      integrable_exp_neg_mul_sq (b := ell / (2 * r)) (div_pos hell (mul_pos (by norm_num) hr))
  have hg := (gaussianKernel_integrable hell).comp_sub_right a
  let c := Real.exp (-ell * a ^ 2 / (2 * r))
  have hc : 0 ≤ c := (Real.exp_pos _).le
  calc
    _ ≤ ∫ z in Ioo a L, c * gaussianKernel ell (z - a) :=
      setIntegral_mono_on hi.integrableOn (hg.const_mul c).integrableOn measurableSet_Ioo
        (fun z hz => gaussian_shift_majorant hell hr hr1 ha hz.1.le)
    _ ≤ ∫ z : ℝ, c * gaussianKernel ell (z - a) :=
      setIntegral_le_integral (hg.const_mul c) (Eventually.of_forall fun z => mul_nonneg hc (Real.exp_pos _).le)
    _ = c * ∫ z : ℝ, gaussianKernel ell z := by rw [integral_const_mul, integral_sub_right_eq_self]
    _ ≤ c * (3 / Real.sqrt ell) := mul_le_mul_of_nonneg_left (gaussianKernel_integral_bound hell) hc
    _ = _ := by dsimp [c]; ring

end HotSpots.Wing
