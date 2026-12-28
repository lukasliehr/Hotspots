import HotSpots.Core.Interval.IntervalBochnerIdentity

/-! The positive Neumann eigenvalue bound from the integrated square identity. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.IntervalCurvature

theorem neumann_energy_identity {a b μ : ℝ} (hab : a ≤ b) {w p u q : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (_hp : ContinuousOn p (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hwd : ∀ x ∈ Icc a b, HasDerivWithinAt w (-p x * w x) (Icc a b) x)
    (hud : ∀ x ∈ Icc a b, HasDerivWithinAt u (q x) (Icc a b) x)
    (hqd : ∀ x ∈ Icc a b, HasDerivWithinAt q (p x * q x - μ * u x) (Icc a b) x)
    (ha : q a = 0) (hb : q b = 0) :
    (∫ x in Ioo a b, w x * q x ^ 2) = μ * ∫ x in Ioo a b, w x * u x ^ 2 := by
  have hc₁ : ContinuousOn (fun x => w x * q x ^ 2) (Icc a b) := hw.mul (hq.pow 2)
  have hc₂ : ContinuousOn (fun x => w x * u x ^ 2) (Icc a b) := hw.mul (hu.pow 2)
  have hi := integral_derivative_zero hab ((hw.mul hu).mul hq)
    (hc₁.sub (continuousOn_const.mul hc₂))
    (F := fun x => w x * u x * q x)
    (D := fun x => w x * q x ^ 2 - μ * (w x * u x ^ 2))
    (fun x hx => by
      convert! ((hwd x hx).mul (hud x hx)).mul (hqd x hx) using 1
      simp only [Pi.mul_apply]
      ring)
    (by rw [ha, hb]; ring)
  rw [integral_sub (hc₁.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((hc₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _), integral_const_mul] at hi
  exact sub_eq_zero.mp hi

theorem classical_eigenvalue_lower_bound {a b μ ρ : ℝ} (hab : a ≤ b) {w p p' u q : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hp' : ContinuousOn p' (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hq : ContinuousOn q (Icc a b))
    (hwd : ∀ x ∈ Icc a b, HasDerivWithinAt w (-p x * w x) (Icc a b) x)
    (hpd : ∀ x ∈ Icc a b, HasDerivWithinAt p (p' x) (Icc a b) x)
    (hud : ∀ x ∈ Icc a b, HasDerivWithinAt u (q x) (Icc a b) x)
    (hqd : ∀ x ∈ Icc a b, HasDerivWithinAt q (p x * q x - μ * u x) (Icc a b) x)
    (ha : q a = 0) (hb : q b = 0)
    (hwn : ∀ x ∈ Icc a b, 0 ≤ w x) (hρ : ∀ x ∈ Icc a b, ρ ≤ p' x)
    (hμ : 0 < μ) (hpos : 0 < ∫ x in Ioo a b, w x * u x ^ 2) : ρ ≤ μ := by
  have hbound := weighted_square_curvature_bound hab hw hp hp' hq
    ((hp.mul hq).sub (continuousOn_const.mul hu)) hwd hpd hqd ha hb hwn hρ
  have he := neumann_energy_identity hab hw hp hu hq hwd hud hqd ha hb
  have heq : (∫ x in Ioo a b, w x * ((p x * q x - μ * u x) - p x * q x) ^ 2) =
      μ ^ 2 * ∫ x in Ioo a b, w x * u x ^ 2 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  change ρ * (∫ x in Ioo a b, w x * q x ^ 2) ≤
    ∫ x in Ioo a b, w x * ((p x * q x - μ * u x) - p x * q x) ^ 2 at hbound
  rw [heq, he] at hbound
  have hh : ρ * (μ * ∫ x in Ioo a b, w x * u x ^ 2) ≤
      μ * (μ * ∫ x in Ioo a b, w x * u x ^ 2) := by nlinarith only [hbound]
  exact (mul_le_mul_iff_left₀ (mul_pos hμ hpos)).mp hh

end HotSpots.IntervalCurvature
