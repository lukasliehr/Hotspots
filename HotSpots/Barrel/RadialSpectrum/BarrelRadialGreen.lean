import HotSpots.Barrel.RadialSpectrum.BarrelRadialRestriction
import HotSpots.Sobolev.Cylinder.IntervalEndpointFormula

/-! Radial integration by parts on a finite interval. The lower-endpoint
term is retained with its exact nonpositive sign. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Barrel

theorem radial_green_finite (p : ℕ) {a : ℝ} (ha1 : a ≤ 1) {H g : ℝ → ℝ}
    (hH : AbsolutelyContinuousOnInterval H a 1) (h1 : H 1 = 0)
    (hd : deriv H =ᵐ[volume.restrict (Ioo a 1)] g) :
    (∫ s in Ioo a 1, (p : ℝ) * s ^ (p - 1) * H s ^ 2) =
      -a ^ p * H a ^ 2 - 2 * ∫ s in Ioo a 1, s ^ p * H s * g s := by
  have hpow : AbsolutelyContinuousOnInterval (fun s : ℝ => s ^ p) a 1 :=
    (contDiff_id.pow p : ContDiff ℝ 1 (fun s : ℝ => s ^ p)).contDiffOn.absolutelyContinuousOnInterval
  have h := (hH.fun_mul hH).integral_mul_deriv_eq_deriv_mul hpow
  rw [intervalIntegral.integral_of_le ha1, intervalIntegral.integral_of_le ha1,
    ← restrict_Ioo_eq_restrict_Ioc] at h
  have hl : (∫ s in Ioo a 1, (H s * H s) * deriv (fun s : ℝ => s ^ p) s) =
      ∫ s in Ioo a 1, (p : ℝ) * s ^ (p - 1) * H s ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      change (H s * H s) * deriv (fun t : ℝ => t ^ p) s = (p : ℝ) * s ^ (p - 1) * H s ^ 2
      rw [deriv_pow_field]
      ring
  have hd2 : deriv (fun s => H s * H s) =ᵐ[volume.restrict (Ioo a 1)] (fun s => 2 * H s * g s) := by
    filter_upwards [ae_restrict_of_ae hH.ae_differentiableAt, ae_restrict_mem measurableSet_Ioo, hd]
      with s hs hsm hds
    have hs' := hs (by simpa only [uIcc_of_le ha1] using Ioo_subset_Icc_self hsm)
    rw [(hs'.hasDerivAt.fun_mul hs'.hasDerivAt).deriv, hds]
    ring
  have hr : (∫ s in Ioo a 1, deriv (fun s => H s * H s) s * s ^ p) =
      2 * ∫ s in Ioo a 1, s ^ p * H s * g s := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hd2] with s hs
    rw [hs]
    ring
  rw [hl, hr] at h
  calc
    _ = H 1 * H 1 * 1 ^ p - H a * H a * a ^ p -
        2 * ∫ s in Ioo a 1, s ^ p * H s * g s := h
    _ = _ := by rw [h1]; ring

theorem radial_green_beta {p : ℕ} (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {H g : ℝ → ℝ} (hH : AbsolutelyContinuousOnInterval H a 1) (h1 : H 1 = 0)
    (hd : deriv H =ᵐ[volume.restrict (Ioo a 1)] g) :
    (∫ s in Ioo a 1, H s ^ 2 ∂beta p) = -a ^ p * H a ^ 2 -
      (2 / (p : ℝ)) * ∫ s in Ioo a 1, H s * (s * g s) ∂beta p := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [beta_setIntegral hp ha, beta_setIntegral hp ha]
  have hcross : (∫ s in Ioo a 1, (p : ℝ) * s ^ (p - 1) * (H s * (s * g s))) =
      (p : ℝ) * ∫ s in Ioo a 1, s ^ p * H s * g s := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      have hs : s ^ (p - 1) * s = s ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
      calc
        _ = (p : ℝ) * (s ^ (p - 1) * s) * H s * g s := by ring
        _ = _ := by rw [hs]; ring
  rw [hcross]
  convert radial_green_finite p ha1 hH h1 hd using 1
  field_simp

end HotSpots.Barrel
