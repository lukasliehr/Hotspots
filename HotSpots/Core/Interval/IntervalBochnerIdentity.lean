import HotSpots.Definitions

/-! A one-dimensional weighted square identity requiring only first derivatives
of the slope. It supplies the curvature estimate without a C3 upgrade. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.IntervalCurvature

theorem integral_derivative_zero {a b : ℝ} (hab : a ≤ b) {F D : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt F (D x) (Icc a b) x)
    (hend : F b = F a) : (∫ x in Ioo a b, D x) = 0 := by
  have hi : IntervalIntegrable D volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hD
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) hi
  rw [intervalIntegral.integral_of_le hab, ← restrict_Ioo_eq_restrict_Ioc, hend, sub_self] at ht
  exact ht

theorem weighted_square_identity {a b : ℝ} (hab : a ≤ b) {w p p' q q' : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hp' : ContinuousOn p' (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hq' : ContinuousOn q' (Icc a b))
    (hwd : ∀ x ∈ Icc a b, HasDerivWithinAt w (-p x * w x) (Icc a b) x)
    (hpd : ∀ x ∈ Icc a b, HasDerivWithinAt p (p' x) (Icc a b) x)
    (hqd : ∀ x ∈ Icc a b, HasDerivWithinAt q (q' x) (Icc a b) x)
    (ha : q a = 0) (hb : q b = 0) :
    (∫ x in Ioo a b, w x * (q' x - p x * q x) ^ 2) =
      (∫ x in Ioo a b, w x * q' x ^ 2) + ∫ x in Ioo a b, w x * p' x * q x ^ 2 := by
  have hc₁ : ContinuousOn (fun x => w x * (q' x - p x * q x) ^ 2) (Icc a b) :=
    hw.mul ((hq'.sub (hp.mul hq)).pow 2)
  have hc₂ : ContinuousOn (fun x => w x * q' x ^ 2) (Icc a b) := hw.mul (hq'.pow 2)
  have hc₃ : ContinuousOn (fun x => w x * p' x * q x ^ 2) (Icc a b) :=
    (hw.mul hp').mul (hq.pow 2)
  have hi := integral_derivative_zero hab ((hw.mul hp).mul (hq.pow 2)).neg
    (hc₁.sub (hc₂.add hc₃))
    (F := fun x => -(w x * p x * q x ^ 2))
    (D := fun x => w x * (q' x - p x * q x) ^ 2 -
      (w x * q' x ^ 2 + w x * p' x * q x ^ 2))
    (fun x hx => by
      convert! (((hwd x hx).mul (hpd x hx)).mul ((hqd x hx).pow 2)).neg using 1
      simp only [Pi.pow_apply, Pi.mul_apply]
      ring)
    (by rw [ha, hb]; ring)
  have hi₁ : IntegrableOn (fun x => w x * (q' x - p x * q x) ^ 2) (Ioo a b) :=
    hc₁.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi₂ : IntegrableOn (fun x => w x * q' x ^ 2) (Ioo a b) :=
    hc₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi₃ : IntegrableOn (fun x => w x * p' x * q x ^ 2) (Ioo a b) :=
    hc₃.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hiSum : IntegrableOn (fun x => w x * q' x ^ 2 + w x * p' x * q x ^ 2) (Ioo a b) :=
    hi₂.add hi₃
  rw [integral_sub hi₁ hiSum, integral_add hi₂ hi₃] at hi
  exact sub_eq_zero.mp hi

theorem weighted_square_curvature_bound {a b ρ : ℝ} (hab : a ≤ b) {w p p' q q' : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hp' : ContinuousOn p' (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hq' : ContinuousOn q' (Icc a b))
    (hwd : ∀ x ∈ Icc a b, HasDerivWithinAt w (-p x * w x) (Icc a b) x)
    (hpd : ∀ x ∈ Icc a b, HasDerivWithinAt p (p' x) (Icc a b) x)
    (hqd : ∀ x ∈ Icc a b, HasDerivWithinAt q (q' x) (Icc a b) x)
    (ha : q a = 0) (hb : q b = 0)
    (hwn : ∀ x ∈ Icc a b, 0 ≤ w x) (hρ : ∀ x ∈ Icc a b, ρ ≤ p' x) :
    ρ * (∫ x in Ioo a b, w x * q x ^ 2) ≤
      ∫ x in Ioo a b, w x * (q' x - p x * q x) ^ 2 := by
  rw [weighted_square_identity hab hw hp hp' hq hq' hwd hpd hqd ha hb]
  have hn : 0 ≤ ∫ x in Ioo a b, w x * q' x ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (hwn x (Ioo_subset_Icc_self hx)) (sq_nonneg _)
  have hi : ρ * (∫ x in Ioo a b, w x * q x ^ 2) ≤
      ∫ x in Ioo a b, w x * p' x * q x ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      (((hw.mul (hq.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
      (((hw.mul hp').mul (hq.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ρ * (w x * q x ^ 2) ≤ w x * p' x * q x ^ 2
    have hh := mul_le_mul_of_nonneg_right (hρ x (Ioo_subset_Icc_self hx))
      (mul_nonneg (hwn x (Ioo_subset_Icc_self hx)) (sq_nonneg (q x)))
    nlinarith only [hh]
  linarith

end HotSpots.IntervalCurvature
