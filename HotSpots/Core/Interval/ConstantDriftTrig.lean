import Mathlib

/-! Explicit oscillatory solutions of the constant-drift interval equation.
The coefficient transformation gives both derivatives without an ODE solver. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace HotSpots.ConstantDrift

def trigMode (c k a b x : ℝ) : ℝ :=
  Real.exp (c * x) * (a * Real.cos (k * x) + b * Real.sin (k * x))

theorem trigMode_smooth (c k a b : ℝ) : ContDiff ℝ ∞ (trigMode c k a b) := by
  unfold trigMode
  fun_prop

theorem trigMode_hasDerivAt (c k a b x : ℝ) :
    HasDerivAt (trigMode c k a b)
      (trigMode c k (c * a + k * b) (c * b - k * a) x) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * x) * c) x :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul c).exp
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (k * t)) (-Real.sin (k * x) * k) x :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul k).cos
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (k * t)) (Real.cos (k * x) * k) x :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul k).sin
  convert he.mul ((hcos.const_mul a).add (hsin.const_mul b)) using 1 <;>
    first | rfl | (simp only [trigMode, Pi.add_apply]; ring)

theorem deriv_trigMode (c k a b : ℝ) :
    deriv (trigMode c k a b) = trigMode c k (c * a + k * b) (c * b - k * a) :=
  funext fun x => (trigMode_hasDerivAt c k a b x).deriv

theorem trigMode_equation (c k a b x : ℝ) :
    -deriv (deriv (trigMode c k a b)) x + (2 * c) * deriv (trigMode c k a b) x =
      (c ^ 2 + k ^ 2) * trigMode c k a b x := by
  rw [deriv_trigMode, deriv_trigMode]
  unfold trigMode
  ring

theorem trigMode_zero (c k a b : ℝ) : trigMode c k a b 0 = a := by simp [trigMode]

theorem trigMode_deriv_zero (c k a b : ℝ) : deriv (trigMode c k a b) 0 = c * a + k * b := by
  rw [deriv_trigMode, trigMode_zero]

end HotSpots.ConstantDrift
