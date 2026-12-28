import HotSpots.Core.Interval.IntervalNormalization

/-! Two strictly positive mixed solutions for the same positive interval
density have the same eigenvalue, by testing their actual weak equations. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Interval

open RealLine

theorem mixed_eigenvalues_eq_of_positive {A μ ν : ℝ} (hA : 0 < A)
    {w f g F G : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 A))
    (hp : ∀ t ∈ Ioo 0 A, 0 < w t)
    (hf : HasWeakDerivative (Ioo 0 A) f g) (hF : HasWeakDerivative (Ioo 0 A) F G)
    (hf0 : ZeroLeft A f) (hF0 : ZeroLeft A F)
    (hfEq : MixedEquation A μ w f g) (hFEq : MixedEquation A ν w F G)
    (hfc : ContinuousOn f (Icc 0 A)) (hFc : ContinuousOn F (Icc 0 A))
    (hfp : ∀ t ∈ Ioo 0 A, 0 < f t) (hFp : ∀ t ∈ Ioo 0 A, 0 < F t) : μ = ν := by
  have h1 := hfEq F G hF hF0
  have h2 := hFEq f g hf hf0
  have hprod : (∫ t in Ioo 0 A, w t * f t * F t) =
      ∫ t in Ioo 0 A, w t * F t * f t := by
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  have hgrad : (∫ t in Ioo 0 A, w t * g t * G t) =
      ∫ t in Ioo 0 A, w t * G t * g t := by
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  have hpos : 0 < ∫ t in Ioo 0 A, w t * f t * F t := by
    rw [← intervalIntegral_eq_setIntegral hA.le]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((hw.mul hfc).mul hFc).intervalIntegrable_of_Icc hA.le)
      (fun t ht => mul_pos (mul_pos (hp t ht) (hfp t ht)) (hFp t ht)) hA
  apply (mul_right_cancel₀ hpos.ne')
  calc
    μ * _ = ∫ t in Ioo 0 A, w t * g t * G t := h1.symm
    _ = ∫ t in Ioo 0 A, w t * G t * g t := hgrad
    _ = ν * ∫ t in Ioo 0 A, w t * f t * F t := by rw [h2, hprod]

end HotSpots.Interval
