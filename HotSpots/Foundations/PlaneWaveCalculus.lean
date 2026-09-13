import HotSpots.Foundations.PlaneWaveIndependence
import HotSpots.Foundations.ClassicalWeightedDivergence

/-! Ambient derivatives of the real plane waves. -/
noncomputable section
set_option autoImplicit false
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff

namespace HotSpots.PlaneWave
open ClassicalPDE
variable {d : ℕ}

theorem cosine_contDiff (ξ : Space d) : ContDiff ℝ ∞ (cosine ξ) :=
  (innerSL ℝ ξ).contDiff.cos

theorem sine_contDiff (ξ : Space d) : ContDiff ℝ ∞ (sine ξ) :=
  (innerSL ℝ ξ).contDiff.sin

theorem profile_gradient (ξ x : Space d) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (inner ℝ ξ x)) :
    gradient (fun y => f (inner ℝ ξ y)) x = deriv f (inner ℝ ξ x) • ξ := by
  have hh := hf.hasDerivAt.comp_hasFDerivAt x (innerSL ℝ ξ).hasFDerivAt
  change HasFDerivAt (fun y => f (inner ℝ ξ y)) _ x at hh
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_smul_left]

theorem cosine_gradient (ξ x : Space d) :
    gradient (cosine ξ) x = -sine ξ x • ξ := by
  change gradient (fun y => Real.cos (inner ℝ ξ y)) x = _
  rw [profile_gradient ξ x (Real.differentiable_cos _), Real.deriv_cos]
  rfl

theorem sine_gradient (ξ x : Space d) :
    gradient (sine ξ) x = cosine ξ x • ξ := by
  change gradient (fun y => Real.sin (inner ℝ ξ y)) x = _
  rw [profile_gradient ξ x (Real.differentiable_sin _), Real.deriv_sin]
  rfl

theorem constant_divergence (ξ x : Space d) :
    coordinateDivergence (fun _ : Space d => ξ) x = 0 := by
  simp [coordinateDivergence, fderiv_const_apply]

theorem cosine_laplacian (ξ x : Space d) :
    (Δ (cosine ξ)) x = -‖ξ‖ ^ 2 * cosine ξ x := by
  have he : gradient (cosine ξ) = fun y => -sine ξ y • ξ := funext (cosine_gradient ξ)
  rw [← coordinateDivergence_gradient (show ContDiff ℝ 2 (cosine ξ) from (cosine_contDiff ξ).of_le (by decide)) x, he,
    coordinateDivergence_smul ((sine_contDiff ξ).of_le (by decide)).neg contDiff_const,
    constant_divergence, mul_zero, zero_add]
  have hg : gradient (fun y => -sine ξ y) x = -cosine ξ x • ξ := by
    change gradient (fun y => (fun t => -Real.sin t) (inner ℝ ξ y)) x = _
    have hh := profile_gradient ξ x (Real.differentiable_sin.neg _)
    have hd : deriv (-Real.sin) (inner ℝ ξ x) = -Real.cos (inner ℝ ξ x) :=
      (Real.hasDerivAt_sin _).neg.deriv
    rw [hd] at hh
    exact hh
  rw [hg, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem sine_laplacian (ξ x : Space d) :
    (Δ (sine ξ)) x = -‖ξ‖ ^ 2 * sine ξ x := by
  have he : gradient (sine ξ) = fun y => cosine ξ y • ξ := funext (sine_gradient ξ)
  rw [← coordinateDivergence_gradient (show ContDiff ℝ 2 (sine ξ) from (sine_contDiff ξ).of_le (by decide)) x, he,
    coordinateDivergence_smul ((cosine_contDiff ξ).of_le (by decide)) contDiff_const,
    constant_divergence, mul_zero, zero_add,
    cosine_gradient, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem square_sum (ξ x : Space d) : cosine ξ x ^ 2 + sine ξ x ^ 2 = 1 := by
  exact Real.cos_sq_add_sin_sq _

theorem gradient_square_sum (ξ x : Space d) :
    ‖gradient (cosine ξ) x‖ ^ 2 + ‖gradient (sine ξ) x‖ ^ 2 = ‖ξ‖ ^ 2 := by
  rw [cosine_gradient, sine_gradient, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq]
  nlinarith [square_sum ξ x]

end HotSpots.PlaneWave
