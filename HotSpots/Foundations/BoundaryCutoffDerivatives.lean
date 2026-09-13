import HotSpots.Foundations.BoundaryRadialCutoff
import HotSpots.Foundations.ScalarGaussianSecondDerivative

/-! Uniform scalar derivative bounds for the fixed radial cutoff. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff NNReal
namespace HotSpots.RadialProjection

theorem profile_deriv : deriv profile = fun s => 4 * deriv Real.smoothTransition (4 * s - 1) := by
  funext s
  change deriv (fun x => Real.smoothTransition (4 * x - 1)) s = _
  have hh := ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable
    one_ne_zero (4 * s - 1)).hasDerivAt.comp s (((hasDerivAt_id s).const_mul 4).sub_const 1)
  simpa only [profile, Function.comp_def, id_eq, mul_one, one_mul, mul_comm] using hh.deriv

theorem profile_second_deriv : deriv (deriv profile) =
    fun s => 16 * deriv (deriv Real.smoothTransition) (4 * s - 1) := by
  rw [profile_deriv]
  funext s
  have hh := ((SmoothTransition.first_contDiff.differentiable (by simp)) (4 * s - 1)).hasDerivAt.comp s
    (((hasDerivAt_id s).const_mul 4).sub_const 1)
  have hk := hh.const_mul 4
  simp only [Function.comp_def, id_eq, mul_one] at hk
  exact hk.deriv.trans (by ring)

theorem profile_derivative_bounds : ∃ M₁ M₂ : ℝ,
    0 < M₁ ∧ 0 < M₂ ∧ (∀ s, |deriv profile s| ≤ M₁) ∧
      (∀ s, |deriv (deriv profile) s| ≤ M₂) := by
  obtain ⟨C₁, C₂, hc₁, hc₂⟩ := SmoothTransition.derivative_bounds
  refine ⟨4 * (C₁ : ℝ) + 1, 16 * (C₂ : ℝ) + 1, by positivity, by positivity, ?_, ?_⟩
  · intro s
    rw [profile_deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h := hc₁ (4 * s - 1)
    rw [Real.norm_eq_abs] at h
    linarith
  · intro s
    rw [profile_second_deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have h := hc₂ (4 * s - 1)
    rw [Real.norm_eq_abs] at h
    linarith

def scaledProfile (R s : ℝ) : ℝ := profile (s / R)

theorem scaledProfile_contDiff (R : ℝ) : ContDiff ℝ ∞ (scaledProfile R) :=
  profile_contDiff.comp (contDiff_id.div_const R)

theorem scaledProfile_deriv (R : ℝ) : deriv (scaledProfile R) = fun s => deriv profile (s / R) / R := by
  funext s
  change deriv (fun x => profile (x / R)) s = _
  have hh := ((profile_contDiff.differentiable (by simp)) (s / R)).hasDerivAt.comp s
    ((hasDerivAt_id s).div_const R)
  simpa only [scaledProfile, Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using hh.deriv

theorem scaledProfile_second_deriv (R : ℝ) : deriv (deriv (scaledProfile R)) =
    fun s => deriv (deriv profile) (s / R) / R ^ 2 := by
  rw [scaledProfile_deriv]
  funext s
  have hpd : ContDiff ℝ ∞ (deriv profile) := (contDiff_infty_iff_deriv.mp profile_contDiff).2
  have hh := ((hpd.differentiable (by simp)) (s / R)).hasDerivAt.comp s
    ((hasDerivAt_id s).div_const R)
  have hk := hh.div_const R
  simp only [Function.comp_def, id_eq, one_div] at hk
  exact hk.deriv.trans (by ring)

end HotSpots.RadialProjection
