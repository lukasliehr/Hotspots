import HotSpots.Sobolev.Interval.IntervalBounds
import HotSpots.Sobolev.Cylinder.SobolevNormFormula

/-! Endpoint values of an AC weak representative are explicit integrals
of the original scalar and derivative. These formulas make cylinder
endpoint measurability independent of any representative choice. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.RealLine

theorem ac_green {A : ℝ} (hA : 0 ≤ A) {F f g ψ : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 A)
    (hfae : F =ᵐ[volume.restrict (Ioo 0 A)] f)
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 A)] g)
    (hψ : AbsolutelyContinuousOnInterval ψ 0 A) :
    (∫ x in Ioo 0 A, g x * ψ x) = F A * ψ A - F 0 * ψ 0 -
      ∫ x in Ioo 0 A, f x * deriv ψ x := by
  have h := hψ.integral_mul_deriv_eq_deriv_mul hF
  rw [intervalIntegral_eq_setIntegral hA, intervalIntegral_eq_setIntegral hA] at h
  have hl : (∫ x in Ioo 0 A, ψ x * deriv F x) = ∫ x in Ioo 0 A, g x * ψ x := by
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx, mul_comm]
  have hr : (∫ x in Ioo 0 A, deriv ψ x * F x) = ∫ x in Ioo 0 A, f x * deriv ψ x := by
    apply integral_congr_ae
    filter_upwards [hfae] with x hx
    rw [hx, mul_comm]
  rw [hl, hr] at h
  simpa only [mul_comm] using h

def leftEndpointValue (A : ℝ) (f g : ℝ → ℝ) : ℝ :=
  A⁻¹ * ((∫ x in Ioo 0 A, f x) - ∫ x in Ioo 0 A, (A - x) * g x)

def rightEndpointValue (A : ℝ) (f g : ℝ → ℝ) : ℝ :=
  A⁻¹ * ((∫ x in Ioo 0 A, f x) + ∫ x in Ioo 0 A, x * g x)

theorem leftEndpointValue_eq {A : ℝ} (hA : 0 < A) {F f g : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 A)
    (hfae : F =ᵐ[volume.restrict (Ioo 0 A)] f)
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 A)] g) : leftEndpointValue A f g = F 0 := by
  have hψ : ContDiff ℝ 1 (fun x : ℝ => A - x) := contDiff_const.sub contDiff_id
  have hdψ (x : ℝ) : deriv (fun s : ℝ => A - s) x = -1 := by
    simp
  have h := ac_green hA.le hF hfae hd hψ.contDiffOn.absolutelyContinuousOnInterval
  simp only [hdψ, sub_self, sub_zero, mul_zero, zero_sub, mul_neg, mul_one, integral_neg] at h
  have hi : (∫ x in Ioo 0 A, (A - x) * g x) = ∫ x in Ioo 0 A, g x * (A - x) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  unfold leftEndpointValue
  rw [hi, h]
  field_simp [hA.ne']
  ring

theorem rightEndpointValue_eq {A : ℝ} (hA : 0 < A) {F f g : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 A)
    (hfae : F =ᵐ[volume.restrict (Ioo 0 A)] f)
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 A)] g) : rightEndpointValue A f g = F A := by
  have h := ac_green hA.le hF hfae hd
    (contDiff_id : ContDiff ℝ 1 (fun x : ℝ => x)).contDiffOn.absolutelyContinuousOnInterval
  change (∫ x in Ioo 0 A, g x * x) = F A * A - F 0 * 0 -
    ∫ x in Ioo 0 A, f x * deriv (fun s : ℝ => s) x at h
  have hdψ (x : ℝ) : deriv (fun s : ℝ => s) x = 1 := (hasDerivAt_id x).deriv
  simp only [hdψ, mul_one, mul_zero, sub_zero] at h
  have hi : (∫ x in Ioo 0 A, x * g x) = ∫ x in Ioo 0 A, g x * x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  unfold rightEndpointValue
  rw [hi, h]
  field_simp [hA.ne']
  ring

theorem ac_endpoint_sq_le {A : ℝ} (hA : 0 < A) {F f g : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 A)
    (hfae : F =ᵐ[volume.restrict (Ioo 0 A)] f)
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 A)] g)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) (hg : MemLp g 2 (volume.restrict (Ioo 0 A)))
    {s : ℝ} (hs : s ∈ Icc 0 A) :
    ‖F s‖ ^ 2 ≤ (2 / A) * (∫ x in Ioo 0 A, ‖f x‖ ^ 2) +
      (2 * A) * (∫ x in Ioo 0 A, ‖g x‖ ^ 2) := by
  have hfF := hf.ae_eq hfae.symm
  have hn : ‖hfF.toLp F‖ = ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_congr_ae hfae]
  have hb := ac_supremum_le hA hF hfF hg hd hs
  rw [hn] at hb
  have hsq := (sq_le_sq₀ (norm_nonneg (F s)) (by positivity)).mpr hb
  have hr : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA.le
  have hri : ((Real.sqrt A)⁻¹) ^ 2 = A⁻¹ := by rw [inv_pow, hr]
  rw [← Sobolev.norm_toLp_sq hf, ← Sobolev.norm_toLp_sq hg]
  have htwo := sq_nonneg ((Real.sqrt A)⁻¹ * ‖hf.toLp f‖ - Real.sqrt A * ‖hg.toLp g‖)
  simp only [add_sq, sub_sq, mul_pow, hri, hr] at hsq htwo
  rw [div_eq_mul_inv]
  nlinarith

end HotSpots.RealLine
