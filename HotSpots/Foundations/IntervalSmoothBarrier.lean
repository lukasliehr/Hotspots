import HotSpots.Foundations.IntervalHeatBarrier

/-! Integration by parts for smooth interval barriers against every actual
mixed graph test, including the sign of the reflecting endpoint term. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace HotSpots.Interval
open RealLine WeightedSobolev
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (w : ℝ → ℝ)
  (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
include hIntegral

theorem smooth_flux_lower_bound {F g p p' : ℝ → ℝ} (c : ℝ)
    (hF : HasWeakDerivative (Ioo 0 A) F g) (hFc : ContinuousOn F (Icc 0 A))
    (hw : ContinuousOn w (Icc 0 A))
    (hpac : AbsolutelyContinuousOnInterval p 0 A) (hp' : ContinuousOn p' (Icc 0 A))
    (hp : EqOn p (fun x => w x * g x) (Icc 0 A))
    (hpd : deriv p =ᵐ[volume.restrict (Ioo 0 A)] p')
    (hEnd : 0 ≤ p A) (hineq : ∀ x ∈ Icc 0 A, c * (w x * F x) ≤ -p' x)
    (v : mixedSpace hA W) (hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x) :
    c * inner ℝ (scalarMap W (ofRealPair W hF)) (scalarMap W v.val) ≤
      energy W (ofRealPair W hF) v.val := by
  obtain ⟨V, hVac, hVae, hVd⟩ := exists_ac_representative hA
    (weak_pair_of_original (hasH1Gradient W v.val))
  have hVc : ContinuousOn V (Icc 0 A) := by
    simpa only [uIcc_of_le hA.le] using hVac.continuousOn
  have hV0 : V 0 = 0 := by
    have he := weightedRepresentative_eq hA W v.val hVc hVae
    exact (he ⟨le_rfl, hA.le⟩).symm.trans v.property
  have hVpos : ∀ x ∈ Icc 0 A, 0 ≤ V x := by
    apply continuous_le_of_ae hA continuousOn_const hVc
    have hh := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae (W.ae_iff.mp hv)
    filter_upwards [hh, hVae] with x hx he
    exact he.symm ▸ hx
  have henergy : energy W (ofRealPair W hF) v.val =
      ∫ x in Ioo 0 A, p x * deriv V x := by
    rw [energy_integral, hIntegral]
    apply integral_congr_ae
    filter_upwards [ofRealPair_gradient W hF, hVd, ae_restrict_mem measurableSet_Ioo] with x hx hd hxI
    simp only [inner_eq, Function.comp_def] at hx hd ⊢
    rw [hd.deriv, hp (Ioo_subset_Icc_self hxI), hx]
    ring
  have hinner : inner ℝ (scalarMap W (ofRealPair W hF)) (scalarMap W v.val) =
      ∫ x in Ioo 0 A, w x * F x * V x := by
    rw [scalar_inner_integral, hIntegral]
    apply integral_congr_ae
    filter_upwards [ofRealPair_scalar W hF, hVae] with x hx he
    simp only [Function.comp_def] at hx he ⊢
    rw [hx, ← he]
    ring
  have hgreen := hpac.integral_mul_deriv_eq_deriv_mul hVac
  rw [intervalIntegral_eq_setIntegral hA.le, intervalIntegral_eq_setIntegral hA.le,
    hV0, mul_zero, sub_zero] at hgreen
  have heder : (∫ x in Ioo 0 A, deriv p x * V x) = ∫ x in Ioo 0 A, p' x * V x :=
    integral_congr_ae (hpd.mul EventuallyEq.rfl)
  rw [heder] at hgreen
  have hbound : c * (∫ x in Ioo 0 A, w x * F x * V x) ≤
      -(∫ x in Ioo 0 A, p' x * V x) := by
    rw [← integral_const_mul, ← integral_neg]
    apply integral_mono_ae
      ((continuousOn_const.mul ((hw.mul hFc).mul hVc)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((hp'.mul hVc).neg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := mul_le_mul_of_nonneg_right (hineq x (Ioo_subset_Icc_self hx))
      (hVpos x (Ioo_subset_Icc_self hx))
    simpa only [Pi.mul_apply, Pi.neg_apply, mul_assoc, neg_mul] using h
  rw [henergy, hinner]
  nlinarith [mul_nonneg hEnd (hVpos A ⟨hA.le, le_rfl⟩)]

end HotSpots.Interval
