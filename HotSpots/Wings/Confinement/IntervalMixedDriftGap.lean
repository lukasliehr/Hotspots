import HotSpots.Core.Interval.IntervalMixedGround
import HotSpots.Sobolev.Cylinder.IntervalEndpointFormula

/-! A lower bound for the actual mixed ground from a lower bound on the
logarithmic drift. The right endpoint term is retained with its positive sign. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Interval

open RealLine WeightedSobolev

theorem classical_mixed_ge_drift {A κ μ : ℝ} {f g : ℝ → ℝ} (hA : 0 < A) (w b : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hb : ContinuousOn b (Icc 0 A))
    (hd : ∀ t ∈ Icc 0 A, HasDerivWithinAt w (-b t * w t) (Icc 0 A) t)
    (hκ : ∀ t ∈ Icc 0 A, κ * t ≤ b t)
    (c : ClassicalFlux A μ w f g) (h0 : c.value 0 = 0) (hEnd : c.flux A = 0)
    (hpos : ∀ t ∈ Ioc 0 A, 0 < c.value t) : κ ≤ μ := by
  have hV : AbsolutelyContinuousOnInterval c.value 0 A := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le hA.le] using
      (c.value_contDiff.of_le (by norm_num) : ContDiffOn ℝ 1 c.value (Icc 0 A))
  have hwac : AbsolutelyContinuousOnInterval w 0 A := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le hA.le] using hw
  have hlin := mixedEquation_linear_test hA
    (mixedEquation_of_classicalFlux hA c hEnd)
  have hlin' : (∫ t in Ioo 0 A, c.flux t) =
      μ * ∫ t in Ioo 0 A, w t * c.value t * t := by
    calc
      _ = ∫ t in Ioo 0 A, w t * g t := integral_congr_ae c.flux_ae
      _ = _ := hlin.trans (congrArg (fun x => _ * x) (integral_congr_ae (by
        filter_upwards [c.value_ae] with t ht
        rw [ht])))
  have hgreen := ac_green hA.le hV (f := c.value) EventuallyEq.rfl
    (within_derivative_ae c.value_derivative) hwac
  have hgreen' : (∫ t in Ioo 0 A, c.flux t) = c.value A * w A +
      ∫ t in Ioo 0 A, b t * w t * c.value t := by
    have hleft : (∫ t in Ioo 0 A, c.flux t / w t * w t) =
        ∫ t in Ioo 0 A, c.flux t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact div_mul_cancel₀ _ (hp t (Ioo_subset_Icc_self ht)).ne'
    have hright : (∫ t in Ioo 0 A, c.value t * deriv w t) =
        -(∫ t in Ioo 0 A, b t * w t * c.value t) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [within_derivative_ae hd] with t ht
      rw [ht]
      ring
    rw [hleft, hright, show c.value 0 = 0 from h0] at hgreen
    simpa only [zero_mul, sub_zero, sub_neg_eq_add] using hgreen
  have hI : 0 < ∫ t in Ioo 0 A, w t * c.value t * t := by
    rw [← intervalIntegral_eq_setIntegral hA.le]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hw.continuousOn.mul c.value_contDiff.continuousOn).mul continuousOn_id
        |>.intervalIntegrable_of_Icc hA.le) _ hA
    intro t ht
    exact mul_pos (mul_pos (hp t (Ioo_subset_Icc_self ht))
      (hpos t ⟨ht.1, ht.2.le⟩)) ht.1
  have hmono : κ * (∫ t in Ioo 0 A, w t * c.value t * t) ≤
      ∫ t in Ioo 0 A, b t * w t * c.value t := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on
      (((continuousOn_const.mul ((hw.continuousOn.mul c.value_contDiff.continuousOn).mul
        continuousOn_id)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((((hb.mul hw.continuousOn).mul c.value_contDiff.continuousOn).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    intro t ht
    change κ * (w t * c.value t * t) ≤ b t * w t * c.value t
    have hv := (hpos t ⟨ht.1, ht.2.le⟩).le
    have hi := mul_le_mul_of_nonneg_right (hκ t (Ioo_subset_Icc_self ht))
      (mul_nonneg (hp t (Ioo_subset_Icc_self ht)).le hv)
    nlinarith only [hi]
  have hend : 0 ≤ c.value A * w A :=
    mul_nonneg (hpos A ⟨hA, le_rfl⟩).le (hp A ⟨hA.le, le_rfl⟩).le
  apply (mul_le_mul_iff_left₀ hI).mp
  nlinarith [hlin', hgreen']

theorem mixed_ground_ge_drift {A κ : ℝ} (hA : 0 < A) (w b : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hb : ContinuousOn b (Icc 0 A))
    (hd : ∀ t ∈ Icc 0 A, HasDerivWithinAt w (-b t * w t) (Icc 0 A) t)
    (hκ : ∀ t ∈ Icc 0 A, κ * t ≤ b t) :
    κ ≤ mixedValue hA (continuousWeight hA w hw.continuousOn hp) 0 := by
  obtain ⟨u⟩ := exists_positive_mixed_ground hA w hw hp
  exact classical_mixed_ge_drift hA w b hw hp hb hd hκ
    u.classical u.left_zero u.right_flux_zero u.positive

end HotSpots.Interval
