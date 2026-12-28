import HotSpots.Core.Interval.IntervalFluxRegularity

/-! The interval Green identity for every H¹ test representative, and the
endpoint conditions detected by the constant and linear tests.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine

theorem weakDerivative_test {A : ℝ} (hA : 0 ≤ A) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasWeakDerivative (Ioo 0 A) φ (deriv φ) :=
  weakDerivative_of_ac_deriv hA
    (hφ.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.absolutelyContinuousOnInterval
    (hφ.continuous.memLp_of_hasCompactSupport hc)
    ((hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv)

theorem within_derivative_ae {A : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 A, HasDerivWithinAt f (g t) (Icc 0 A) t) :
    deriv f =ᵐ[volume.restrict (Ioo 0 A)] g := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv

namespace ClassicalFlux

variable {A μ : ℝ} {w f g : ℝ → ℝ}

theorem green_identity (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    {v h V : ℝ → ℝ} (hV : AbsolutelyContinuousOnInterval V 0 A)
    (hv : V =ᵐ[volume.restrict (Ioo 0 A)] v)
    (hd : deriv V =ᵐ[volume.restrict (Ioo 0 A)] h) :
    (∫ t in Ioo 0 A, w t * g t * h t) - μ * (∫ t in Ioo 0 A, w t * f t * v t) =
      c.flux A * V A - c.flux 0 * V 0 := by
  have hP : AbsolutelyContinuousOnInterval c.flux 0 A := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le hA.le] using c.flux_contDiff
  have hi := hP.integral_mul_deriv_eq_deriv_mul hV
  rw [intervalIntegral_eq_setIntegral hA.le, intervalIntegral_eq_setIntegral hA.le] at hi
  have hleft : (∫ t in Ioo 0 A, c.flux t * deriv V t) = ∫ t in Ioo 0 A, w t * g t * h t := by
    apply integral_congr_ae
    filter_upwards [c.flux_ae, hd] with t ht hdt
    rw [ht, hdt]
  have hright : (∫ t in Ioo 0 A, deriv c.flux t * V t) =
      -μ * ∫ t in Ioo 0 A, w t * f t * v t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [within_derivative_ae c.flux_derivative, c.value_ae, hv] with t ht hFt hvt
    rw [ht, hFt, hvt]
    ring
  rw [hleft, hright] at hi
  linarith

theorem right_flux_zero (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (hlinear : (∫ t in Ioo 0 A, w t * g t) = μ * ∫ t in Ioo 0 A, w t * f t * t) :
    c.flux A = 0 := by
  have hi := c.green_identity hA
    (v := fun t => t) (h := fun _ => 1) (V := fun t => t)
    (contDiff_id.contDiffOn.absolutelyContinuousOnInterval) EventuallyEq.rfl
    (Eventually.of_forall fun t => deriv_id t)
  simp only [mul_one, mul_zero, sub_zero, hlinear, sub_self] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_right hA.ne'

theorem left_flux_zero (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (hconstant : μ * (∫ t in Ioo 0 A, w t * f t) = 0)
    (hlinear : (∫ t in Ioo 0 A, w t * g t) = μ * ∫ t in Ioo 0 A, w t * f t * t) :
    c.flux 0 = 0 := by
  have hi := c.green_identity hA
    (v := fun _ => 1) (h := fun _ => 0) (V := fun _ => 1)
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval) EventuallyEq.rfl
    (Eventually.of_forall fun t => deriv_const t 1)
  simp only [mul_zero, integral_zero, mul_one, hconstant, sub_self,
    c.right_flux_zero hA hlinear, zero_sub] at hi
  linarith

theorem weak_identity_of_neumann (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (h0 : c.flux 0 = 0) (hEnd : c.flux A = 0)
    {v h : ℝ → ℝ} (hv : HasWeakDerivative (Ioo 0 A) v h) :
    (∫ t in Ioo 0 A, w t * g t * h t) = μ * ∫ t in Ioo 0 A, w t * f t * v t := by
  obtain ⟨V, hVac, hVae, hVd⟩ := exists_ac_representative hA hv
  have hi := c.green_identity hA hVac hVae (hVd.mono fun _ ht => ht.deriv)
  rw [h0, hEnd, zero_mul, zero_mul, sub_self, sub_eq_zero] at hi
  exact hi

theorem weak_identity_of_mixed (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (hEnd : c.flux A = 0) {v h V : ℝ → ℝ}
    (hV : AbsolutelyContinuousOnInterval V 0 A) (h0 : V 0 = 0)
    (hv : V =ᵐ[volume.restrict (Ioo 0 A)] v)
    (hd : deriv V =ᵐ[volume.restrict (Ioo 0 A)] h) :
    (∫ t in Ioo 0 A, w t * g t * h t) = μ * ∫ t in Ioo 0 A, w t * f t * v t := by
  have hi := c.green_identity hA hV hv hd
  rw [h0, hEnd, zero_mul, mul_zero, sub_self, sub_eq_zero] at hi
  exact hi

end ClassicalFlux
end HotSpots.RealLine
