import HotSpots.Wings.Confinement.WeightedSlabSections
import HotSpots.Wings.Confinement.WingFiberMass
import HotSpots.Core.SpectralGap.WeightRealIntegral

/-! Integrate the exact wing estimate on the actual weighted slab fibers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Wing

open Cylinder WeightedSobolev

theorem slab_wing_mass {n : ℕ} {s t C ell : ℝ} {B : Set (Space n)}
    (hst : s < t) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hC : 0 < C) (hell : 0 < ell) (hcut : C / Real.sqrt ell < t - s)
    (r : Space n → ℝ) (hr : ∀ y ∈ B, 0 < r y ∧ r y ≤ 1)
    (w : Space (n + 1) → ℝ) (W : Weight (slab s t B))
    (hW : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (slab s t B)] w)
    (hwc : ∀ y ∈ B, ContinuousOn (fun x => w (point n (x + s, y))) (Icc 0 (t - s)))
    (hwp : ∀ y ∈ B, ∀ x ∈ Icc 0 (t - s), 0 ≤ w (point n (x + s, y)))
    (hwm : ∀ y ∈ B, AntitoneOn (fun x => w (point n (x + s, y))) (Icc 0 (t - s)))
    (hPure : ∀ y ∈ B, ∀ x ∈ Icc (C / Real.sqrt ell) (t - s),
      w (point n (x + s, y)) = Real.exp (-ell * x ^ 2 / (2 * r y)))
    (u : graph W)
    (htraceInt : IntegrableOn (fun y => w (point n (s, y)) *
      (weightedSlabTrace hst ho hb hc hn false W u y) ^ 2) B) :
    (∫ z in slab s t B, w z * scalarMap W u z ^ 2) ≤
      ((2 * C + 12) / Real.sqrt ell) *
        (∫ y in B, w (point n (s, y)) * (weightedSlabTrace hst ho hb hc hn false W u y) ^ 2) +
      ((C ^ 2 + 12 * C + 2) / ell) * ∫ z in slab s t B, w z * axial n (gradientMap W u z) ^ 2 := by
  have hfi : IntegrableOn (fun z => w z * scalarMap W u z ^ 2) (slab s t B) :=
    (W.integrable_real_density_iff hW _).mp (Lp.memLp (scalarMap W u)).integrable_sq
  have hgi : IntegrableOn (fun z => w z * axial n (gradientMap W u z) ^ 2) (slab s t B) :=
    (W.integrable_real_density_iff hW _).mp ((axial n).comp_memLp' (Lp.memLp (gradientMap W u))).integrable_sq
  have hsec : ∀ᵐ y ∂volume.restrict B,
      (∫ x in Ioo s t, w (point n (x, y)) * scalarMap W u (point n (x, y)) ^ 2) ≤
        ((2 * C + 12) / Real.sqrt ell) * w (point n (s, y)) *
          (weightedSlabTrace hst ho hb hc hn false W u y) ^ 2 +
        ((C ^ 2 + 12 * C + 2) / ell) *
          ∫ x in Ioo s t, w (point n (x, y)) * axial n (gradientMap W u (point n (x, y))) ^ 2 := by
    filter_upwards [weightedSlab_sections hst ho hb hc hn W u, ae_restrict_mem ho.measurableSet] with y hy hyB
    obtain ⟨hweak, q, hqac, hqae, hqd, hq0, _⟩ := hy
    have h := fiber_mass_exact_constants hC hell hcut (hr y hyB).1 (hr y hyB).2 hqac hweak.2.1
      (hqd.mono fun x hx => hx.deriv) (hwc y hyB) (hwp y hyB) (hwm y hyB) (hPure y hyB)
    change (∫ x in Ioo 0 (t - s), w (point n (x + s, y)) * q x ^ 2) ≤
      ((2 * C + 12) / Real.sqrt ell) * w (point n (0 + s, y)) * q 0 ^ 2 +
        ((C ^ 2 + 12 * C + 2) / ell) *
          ∫ x in Ioo 0 (t - s), w (point n (x + s, y)) * axial n (gradientMap W u (point n (x + s, y))) ^ 2 at h
    have he (f : ℝ → ℝ) :
        (∫ x in Ioo 0 (t - s), w (point n (x + s, y)) * f (x + s) ^ 2) =
          ∫ x in Ioo s t, w (point n (x, y)) * f x ^ 2 :=
      RealLine.integral_add_interval hst.le (fun x => w (point n (x, y)) * f x ^ 2)
    have hqInt : (∫ x in Ioo 0 (t - s), w (point n (x + s, y)) * q x ^ 2) =
        ∫ x in Ioo s t, w (point n (x, y)) * scalarMap W u (point n (x, y)) ^ 2 := by
      calc
        _ = ∫ x in Ioo 0 (t - s), w (point n (x + s, y)) * scalarMap W u (point n (x + s, y)) ^ 2 :=
          integral_congr_ae (hqae.mono fun x hx => congrArg (fun v : ℝ => w (point n (x + s, y)) * v ^ 2) hx)
        _ = _ := he (fun x => scalarMap W u (point n (x, y)))
    have hgInt := he (fun x => axial n (gradientMap W u (point n (x, y))))
    have hvalue : w (point n (0 + s, y)) * q 0 ^ 2 =
        w (point n (s, y)) * (weightedSlabTrace hst ho hb hc hn false W u y) ^ 2 := by
      exact congrArg₂ (fun v q : ℝ => v * q ^ 2) (congrArg (fun x => w (point n (x, y))) (zero_add s)) hq0
    have hright := congrArg₂ (fun v e : ℝ => ((2 * C + 12) / Real.sqrt ell) * v +
      ((C ^ 2 + 12 * C + 2) / ell) * e) hvalue hgInt
    exact hqInt.symm.trans_le (h.trans_eq (by simpa only [mul_assoc] using hright))
  have h := integral_mono_ae (slab_fiber_integral_integrable hfi)
    ((htraceInt.const_mul ((2 * C + 12) / Real.sqrt ell)).add
      ((slab_fiber_integral_integrable hgi).const_mul ((C ^ 2 + 12 * C + 2) / ell)))
    (hsec.mono fun y hy => by simpa only [Pi.add_apply, mul_assoc] using hy)
  simp only [Pi.add_apply] at h
  rw [integral_add (htraceInt.const_mul _) ((slab_fiber_integral_integrable hgi).const_mul _),
    integral_const_mul, integral_const_mul, ← slab_integral_fibers hfi, ← slab_integral_fibers hgi] at h
  exact h

end HotSpots.Wing
