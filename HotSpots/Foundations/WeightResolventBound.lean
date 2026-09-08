import HotSpots.Foundations.WeightResidualIntegral
import HotSpots.Foundations.ChangedStepPowers

/-! The exact integral estimate for the actual changing-weight Neumann resolvents. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W V : Weight D)

theorem stepSize_sq_integral {h : ℝ} (hh : 0 ≤ h) (u : graph W) :
    stepSize W h u ^ 2 = ∫ x in D, (W.density x : ℝ) *
      ((scalarMap W u x) ^ 2 + h * ‖gradientMap W u x‖ ^ 2) := by
  have hs : Integrable (fun x => ‖scalarMap W u x‖ ^ 2) W.measure :=
    (Lp.memLp (scalarMap W u)).norm.integrable_sq
  have hg : Integrable (fun x => ‖gradientMap W u x‖ ^ 2) W.measure :=
    (Lp.memLp (gradientMap W u)).norm.integrable_sq
  rw [stepSize_sq W hh, BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral,
    ← integral_const_mul, ← integral_add hs (hg.const_mul h), W.integral_density]
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]

theorem stepSize_sqrt_integral {h : ℝ} (hh : 0 ≤ h) (u : graph W) :
    Real.sqrt (∫ x in D, (W.density x : ℝ) *
      ((scalarMap W u x) ^ 2 + h * ‖gradientMap W u x‖ ^ 2)) = stepSize W h u := by
  rw [← stepSize_sq_integral W hh, Real.sqrt_sq_eq_abs, abs_of_nonneg (stepSize_nonneg W h u)]

/-- The two inputs and both actual gradients are transported by the canonical equivalence. -/
theorem weight_resolvent_bound {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂volume.restrict D, |(V.density x : ℝ) / (W.density x : ℝ) - 1| ≤ δ)
    (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    let u := neumannStepLift W h hh f
    let u' := changeWeight V W (neumannStepLift V h hh (W.changeL2 V f))
    let e := u' - u
    Real.sqrt (∫ x in D, (W.density x : ℝ) *
      ((scalarMap W e x) ^ 2 + h * ‖gradientMap W e x‖ ^ 2)) ≤ (2 * δ / (1 - δ)) * ‖f‖ := by
  intro u u' e
  rw [stepSize_sqrt_integral W hh.le]
  exact changedStep_graph_bound W V hδ hsmall ((W.relativeDensity_close_iff V).mpr hclose) h hh f

/-- All powers, including the zeroth, have the same base-norm bound. -/
theorem weight_resolvent_power_bound {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂volume.restrict D, |(V.density x : ℝ) / (W.density x : ℝ) - 1| ≤ δ)
    (h : ℝ) (hh : 0 < h) (N : ℕ) :
    ‖changedStep W V h hh ^ N‖ ≤ Real.sqrt ((1 + δ) / (1 - δ)) :=
  changedStep_pow_opNorm W V hδ hsmall ((W.relativeDensity_close_iff V).mpr hclose) h hh N

end HotSpots.WeightedSobolev
