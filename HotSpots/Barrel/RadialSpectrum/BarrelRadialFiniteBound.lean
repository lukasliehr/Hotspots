import HotSpots.Barrel.RadialSpectrum.BarrelRadialGreen
import HotSpots.Core.SpectralGap.ProbabilityVariance

/-! The exact radial anchored inequality on each finite interval [a,1]. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Barrel

theorem square_bound_of_cross {I E J c A : ℝ} (hI : 0 ≤ I) (hE : 0 ≤ E)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hgreen : I = -A - c * J) (hcs : J ^ 2 ≤ I * E) :
    I ≤ c ^ 2 * E := by
  have hib : I ≤ c * |J| := by
    have h := mul_le_mul_of_nonneg_left (neg_le_abs J) hc
    nlinarith
  have hisq := (sq_le_sq₀ hI (mul_nonneg hc (abs_nonneg J))).mpr hib
  rw [mul_pow, sq_abs] at hisq
  have hprod : I * I ≤ I * (c ^ 2 * E) := by
    have h := hisq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg c))
    nlinarith
  by_cases hzero : I = 0
  · rw [hzero]
    positivity
  · exact le_of_mul_le_mul_left hprod (lt_of_le_of_ne hI (Ne.symm hzero))

theorem radial_finite_bound {p : ℕ} (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {H g : ℝ → ℝ} (hH : AbsolutelyContinuousOnInterval H a 1) (h1 : H 1 = 0)
    (hd : deriv H =ᵐ[volume.restrict (Ioo a 1)] g)
    (hH2 : MemLp H 2 ((beta p).restrict (Ioo a 1)))
    (hg2 : MemLp (fun s => s * g s) 2 ((beta p).restrict (Ioo a 1))) :
    (∫ s in Ioo a 1, H s ^ 2 ∂beta p) ≤
      (4 / (p : ℝ) ^ 2) * ∫ s in Ioo a 1, s ^ 2 * g s ^ 2 ∂beta p := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := square_bound_of_cross
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    (by positivity : (0 : ℝ) ≤ 2 / (p : ℝ))
    (mul_nonneg (pow_nonneg ha p) (sq_nonneg (H a)))
    (by simpa only [neg_mul] using radial_green_beta hp ha ha1 hH h1 hd)
    (FiniteMean.integral_mul_sq_le hH2 hg2)
  have hc : (2 / (p : ℝ)) ^ 2 = 4 / (p : ℝ) ^ 2 := by ring
  simpa only [hc, mul_pow] using h

end HotSpots.Barrel
