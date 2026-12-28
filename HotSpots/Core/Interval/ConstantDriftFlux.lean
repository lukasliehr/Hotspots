import HotSpots.Core.Interval.IntervalClassicalConverse

/-! Explicit constant-drift solutions give actual weak interval solutions
through the positive exponential density and weighted flux. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.ConstantDrift

open RealLine

def weight (c x : ℝ) : ℝ := Real.exp (-(2 * c) * x)

theorem weight_smooth (c : ℝ) : ContDiff ℝ ∞ (weight c) := by
  unfold weight
  fun_prop

theorem weight_pos (c x : ℝ) : 0 < weight c x := Real.exp_pos _

theorem weight_hasDerivAt (c x : ℝ) :
    HasDerivAt (weight c) (-(2 * c) * weight c x) x := by
  unfold weight
  simpa only [id_eq, mul_one, one_mul, mul_comm] using
    ((hasDerivAt_id x).const_mul (-(2 * c))).exp

def fluxOfGlobal {A μ : ℝ} (c : ℝ) (F : ℝ → ℝ)
    (hF : ContDiff ℝ 2 F)
    (hEq : ∀ t ∈ Icc 0 A, -deriv (deriv F) t + 2 * c * deriv F t = μ * F t) :
    ClassicalFlux A μ (weight c) F (deriv F) where
  value := F
  flux := fun t => weight c t * deriv F t
  value_contDiff := hF.contDiffOn
  flux_contDiff := ((weight_smooth c).of_le (by simp) : ContDiff ℝ 1 (weight c)).contDiffOn.mul
    (hF.deriv' : ContDiff ℝ 1 (deriv F)).contDiffOn
  value_ae := EventuallyEq.rfl
  flux_ae := EventuallyEq.rfl
  value_derivative := by
    intro t ht
    rw [mul_div_cancel_left₀ _ (weight_pos c t).ne']
    exact ((hF.differentiable (by norm_num)) t).hasDerivAt.hasDerivWithinAt
  flux_derivative := by
    intro t ht
    have hd := ((weight_hasDerivAt c t).mul
      (hF.differentiable_deriv_two t).hasDerivAt).hasDerivWithinAt (s := Icc 0 A)
    convert hd using 1 <;> first | rfl | nlinarith [congrArg (fun z => weight c t * z) (hEq t ht)]

theorem mixed_weak_of_global {A μ : ℝ} (hA : 0 < A) (c : ℝ) (F : ℝ → ℝ)
    (hF : ContDiff ℝ 2 F)
    (hEq : ∀ t ∈ Icc 0 A, -deriv (deriv F) t + 2 * c * deriv F t = μ * F t)
    (h0 : F 0 = 0) (hEnd : deriv F A = 0) :
    HasWeakDerivative (Ioo 0 A) F (deriv F) ∧ Interval.ZeroLeft A F ∧
      Interval.MixedEquation A μ (weight c) F (deriv F) := by
  let d := fluxOfGlobal c F hF hEq
  refine ⟨d.hasWeakDerivative hA (weight_smooth c).continuous.continuousOn
    (fun t _ => weight_pos c t), ?_, ?_⟩
  · exact ⟨F, (hF.of_le (by norm_num) : ContDiff ℝ 1 F).contDiffOn.absolutelyContinuousOnInterval,
      EventuallyEq.rfl, h0⟩
  · exact Interval.mixedEquation_of_classicalFlux hA d
      (by change weight c A * deriv F A = 0; rw [hEnd, mul_zero])

end HotSpots.ConstantDrift
