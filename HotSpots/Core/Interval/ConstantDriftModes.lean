import HotSpots.Core.Interval.ConstantDriftTrig

/-! The nonoscillatory and repeated-root constant-drift solutions, with
explicit derivatives and the normalized left Neumann residuals. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace HotSpots.ConstantDrift

def hyperMode (c q a b x : ℝ) : ℝ :=
  Real.exp (c * x) * (a * Real.cosh (q * x) + b * Real.sinh (q * x))

theorem hyperMode_smooth (c q a b : ℝ) : ContDiff ℝ ∞ (hyperMode c q a b) := by
  unfold hyperMode
  fun_prop

theorem hyperMode_hasDerivAt (c q a b x : ℝ) :
    HasDerivAt (hyperMode c q a b)
      (hyperMode c q (c * a + q * b) (c * b + q * a) x) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * x) * c) x :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul c).exp
  have hcos : HasDerivAt (fun t : ℝ => Real.cosh (q * t)) (Real.sinh (q * x) * q) x :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul q).cosh
  have hsin : HasDerivAt (fun t : ℝ => Real.sinh (q * t)) (Real.cosh (q * x) * q) x :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul q).sinh
  convert he.mul ((hcos.const_mul a).add (hsin.const_mul b)) using 1 <;>
    first | rfl | (simp only [hyperMode, Pi.add_apply]; ring)

theorem deriv_hyperMode (c q a b : ℝ) :
    deriv (hyperMode c q a b) = hyperMode c q (c * a + q * b) (c * b + q * a) :=
  funext fun x => (hyperMode_hasDerivAt c q a b x).deriv

theorem hyperMode_equation (c q a b x : ℝ) :
    -deriv (deriv (hyperMode c q a b)) x + 2 * c * deriv (hyperMode c q a b) x =
      (c ^ 2 - q ^ 2) * hyperMode c q a b x := by
  rw [deriv_hyperMode, deriv_hyperMode]
  unfold hyperMode
  ring

theorem hyperMode_zero (c q a b : ℝ) : hyperMode c q a b 0 = a := by simp [hyperMode]

def affineMode (c a b x : ℝ) : ℝ := Real.exp (c * x) * (a + b * x)

theorem affineMode_smooth (c a b : ℝ) : ContDiff ℝ ∞ (affineMode c a b) := by
  unfold affineMode
  fun_prop

theorem affineMode_hasDerivAt (c a b x : ℝ) :
    HasDerivAt (affineMode c a b) (affineMode c (c * a + b) (c * b) x) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * x) * c) x :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul c).exp
  have hl : HasDerivAt (fun t : ℝ => a + b * t) b x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul b).const_add a
  convert he.mul hl using 1 <;> first | rfl | (unfold affineMode; ring)

theorem deriv_affineMode (c a b : ℝ) :
    deriv (affineMode c a b) = affineMode c (c * a + b) (c * b) :=
  funext fun x => (affineMode_hasDerivAt c a b x).deriv

theorem affineMode_equation (c a b x : ℝ) :
    -deriv (deriv (affineMode c a b)) x + 2 * c * deriv (affineMode c a b) x =
      c ^ 2 * affineMode c a b x := by
  rw [deriv_affineMode, deriv_affineMode]
  unfold affineMode
  ring

theorem affineMode_zero (c a b : ℝ) : affineMode c a b 0 = a := by simp [affineMode]

theorem neumann_trig_deriv (c q x : ℝ) (hq : q ≠ 0) :
    deriv (trigMode c q 1 (-c / q)) x =
      -(Real.exp (c * x) * ((c ^ 2 + q ^ 2) / q) * Real.sin (q * x)) := by
  rw [deriv_trigMode]
  unfold trigMode
  field_simp
  ring

theorem neumann_hyper_deriv (c q x : ℝ) (hq : q ≠ 0) :
    deriv (hyperMode c q 1 (-c / q)) x =
      -(Real.exp (c * x) * ((c ^ 2 - q ^ 2) / q) * Real.sinh (q * x)) := by
  rw [deriv_hyperMode]
  unfold hyperMode
  field_simp
  ring

theorem neumann_affine_deriv (c x : ℝ) :
    deriv (affineMode c 1 (-c)) x = -(Real.exp (c * x) * c ^ 2 * x) := by
  rw [deriv_affineMode]
  unfold affineMode
  ring

end HotSpots.ConstantDrift
