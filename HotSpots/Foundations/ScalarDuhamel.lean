import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Variation of constants from an almost-everywhere scalar ODE. Absolute
continuity, rather than source continuity, is the relevant solution class. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots

theorem scalar_duhamel {u F : ℝ → ℝ} (lam t : ℝ)
    (hu : AbsolutelyContinuousOnInterval u 0 t)
    (hODE : ∀ᵐ s ∂volume, s ∈ uIcc 0 t → HasDerivAt u (F s - lam * u s) s) :
    u t = Real.exp (-lam * t) * u 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * F s := by
  have hc : ContDiff ℝ 1 (fun s : ℝ => Real.exp (lam * s)) := by fun_prop
  have hac := hc.contDiffOn.absolutelyContinuousOnInterval (a := (0 : ℝ)) (b := t)
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => Real.exp (lam * r))
      (lam * Real.exp (lam * s)) s := by
    simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id s).const_mul lam).exp
  have hprod : ∀ᵐ s ∂volume, s ∈ uIcc 0 t →
      deriv (fun r => Real.exp (lam * r) * u r) s = Real.exp (lam * s) * F s := by
    filter_upwards [hODE] with s hs hst
    have h := (hd s).mul (hs hst)
    convert h.deriv using 1 <;> first | rfl | ring
  have hFTC : (∫ s in (0 : ℝ)..t, Real.exp (lam * s) * F s) =
      Real.exp (lam * t) * u t - u 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..t, deriv (fun r => Real.exp (lam * r) * u r) s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hprod] with s hs hst
        exact (hs (uIoc_subset_uIcc hst)).symm
      _ = _ := by simpa only [mul_zero, Real.exp_zero, one_mul] using (hac.fun_mul hu).integral_deriv_eq_sub
  have he (s : ℝ) : Real.exp (-lam * (t - s)) * F s =
      Real.exp (-lam * t) * (Real.exp (lam * s) * F s) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, hFTC]
  symm
  calc
    _ = (Real.exp (-lam * t) * Real.exp (lam * t)) * u t := by ring
    _ = u t := by rw [← Real.exp_add]; simp

end HotSpots
