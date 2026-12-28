import HotSpots.Core.SpectralGap.IntervalACWeakPair
import HotSpots.Sobolev.Cylinder.IntervalEndpointFormula

/-! Explicit endpoint formulas on arbitrary nondegenerate intervals. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.RealLine

theorem ac_green_interval {a b : ℝ} (hab : a ≤ b) {F f g ψ : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hfae : F =ᵐ[volume.restrict (Ioo a b)] f)
    (hd : deriv F =ᵐ[volume.restrict (Ioo a b)] g)
    (hψ : AbsolutelyContinuousOnInterval ψ a b) :
    (∫ x in Ioo a b, g x * ψ x) = F b * ψ b - F a * ψ a -
      ∫ x in Ioo a b, f x * deriv ψ x := by
  have h := hψ.integral_mul_deriv_eq_deriv_mul hF
  rw [intervalIntegral_eq_setIntegral hab, intervalIntegral_eq_setIntegral hab] at h
  have hl : (∫ x in Ioo a b, ψ x * deriv F x) = ∫ x in Ioo a b, g x * ψ x := by
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx, mul_comm]
  have hr : (∫ x in Ioo a b, deriv ψ x * F x) = ∫ x in Ioo a b, f x * deriv ψ x := by
    apply integral_congr_ae
    filter_upwards [hfae] with x hx
    rw [hx, mul_comm]
  rw [hl, hr] at h
  simpa only [mul_comm] using h

def rightEndpointOn (a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  (b - a)⁻¹ * ((∫ x in Ioo a b, f x) + ∫ x in Ioo a b, (x - a) * g x)

theorem rightEndpointOn_eq {a b : ℝ} (hab : a < b) {F f g : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hfae : F =ᵐ[volume.restrict (Ioo a b)] f)
    (hd : deriv F =ᵐ[volume.restrict (Ioo a b)] g) :
    rightEndpointOn a b f g = F b := by
  have hψ : ContDiff ℝ 1 (fun x : ℝ => x - a) := contDiff_id.sub contDiff_const
  have hdψ (x : ℝ) : deriv (fun s : ℝ => s - a) x = 1 := by simp
  have h := ac_green_interval hab.le hF hfae hd hψ.contDiffOn.absolutelyContinuousOnInterval
  simp only [hdψ, sub_self, mul_zero, sub_zero, mul_one] at h
  have hi : (∫ x in Ioo a b, (x - a) * g x) = ∫ x in Ioo a b, g x * (x - a) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  unfold rightEndpointOn
  rw [hi, h]
  field_simp [(sub_pos.mpr hab).ne']
  ring

theorem continuous_representative_unique_interval {a b : ℝ} (hab : a < b) {F H : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hH : ContinuousOn H (Icc a b))
    (heq : F =ᵐ[volume.restrict (Ioo a b)] H) : EqOn F H (Icc a b) := by
  rw [restrict_open_closed] at heq
  exact Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hab) heq hF hH

theorem rightEndpointOn_eq_of_continuous {a b : ℝ} (hab : a < b) {F H f g : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hfae : F =ᵐ[volume.restrict (Ioo a b)] f)
    (hd : deriv F =ᵐ[volume.restrict (Ioo a b)] g)
    (hH : ContinuousOn H (Icc a b)) (hHae : H =ᵐ[volume.restrict (Ioo a b)] f) :
    rightEndpointOn a b f g = H b := by
  rw [rightEndpointOn_eq hab hF hfae hd]
  exact continuous_representative_unique_interval hab
    (by simpa only [uIcc_of_le hab.le] using hF.continuousOn)
    hH (hfae.trans hHae.symm) ⟨hab.le, le_rfl⟩

end HotSpots.RealLine
