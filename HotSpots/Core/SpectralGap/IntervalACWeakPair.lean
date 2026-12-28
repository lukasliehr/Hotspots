import HotSpots.Sobolev.Interval.IntervalRepresentative

/-! Absolute continuity and L2 derivative data give the original weak pair
on every real interval, with no boundary values required. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.RealLine

theorem weakDerivative_of_ac_interval {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hf₂ : MemLp f 2 (volume.restrict (Ioo a b)))
    (hg₂ : MemLp g 2 (volume.restrict (Ioo a b)))
    (hd : deriv f =ᵐ[volume.restrict (Ioo a b)] g) :
    HasWeakDerivative (Ioo a b) f g := by
  refine ⟨hf₂, hg₂, ?_⟩
  intro φ hφ hc hs
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.absolutelyContinuousOnInterval
  have ha : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (hs hx).1.false)
  have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (hs hx).2.false)
  have hi := hf.integral_mul_deriv_eq_deriv_mul hφac
  rw [intervalIntegral_eq_setIntegral hab, intervalIntegral_eq_setIntegral hab, ha, hb] at hi
  simp only [mul_zero, sub_self, zero_sub] at hi
  rw [hi]
  congr 1
  exact integral_congr_ae (hd.mul EventuallyEq.rfl)

theorem weakDerivative_of_ac_deriv_interval {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hf₂ : MemLp f 2 (volume.restrict (Ioo a b)))
    (hd₂ : MemLp (deriv f) 2 (volume.restrict (Ioo a b))) :
    HasWeakDerivative (Ioo a b) f (deriv f) :=
  weakDerivative_of_ac_interval hab hf hf₂ hd₂ EventuallyEq.rfl

end HotSpots.RealLine
