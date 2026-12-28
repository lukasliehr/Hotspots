import HotSpots.Heat.Gradient.TangentLevelCurve
import HotSpots.Heat.Gradient.NormalDifferential
import HotSpots.Heat.Gradient.ConvexHessianSign

/-! The exact outward derivative of the squared Neumann gradient on a
regular convex level, obtained by differentiating an actual tangent curve. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
open NormalCoordinates
variable {d : ℕ} {q f : Space d → ℝ} {x : Space d} {c : ℝ}

theorem neumann_tangent_identity (hq : ContDiff ℝ ∞ q) (hx : q x = c)
    (hg : gradient q x ≠ 0) (hf : ContDiffAt ℝ 2 f x)
    (hn : ∀ y, q y = c → inner ℝ (gradient f y) (unitNormal (gradient q y)) = 0) :
    inner ℝ ((fderiv ℝ (gradient f) x) (gradient f x)) (unitNormal (gradient q x)) +
      inner ℝ (gradient f x)
        ((fderiv ℝ (fun y => unitNormal (gradient q y)) x) (gradient f x)) = 0 := by
  have ht : inner ℝ (gradient q x) (gradient f x) = 0 := by
    have h := hn x hx
    rw [unitNormal, real_inner_smul_right] at h
    have hi : ‖gradient q x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hg)
    rw [real_inner_comm]
    exact (mul_eq_zero.mp h).resolve_left hi
  obtain ⟨γ, hγ0, _, hγ, hlevel⟩ := tangent_level_curve hq hx hg ht
  have hdf : DifferentiableAt ℝ (gradient f) (γ 0) := by
    rw [hγ0]; exact gradient_differentiableAt hf
  have hdq : DifferentiableAt ℝ (fun y => unitNormal (gradient q y)) (γ 0) := by
    rw [hγ0]
    exact unitNormal_differentiableAt
      (gradient_differentiableAt (hq.contDiffAt.of_le (by decide))) hg
  have hf' := hdf.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hq' := hdq.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hprod := hf'.inner ℝ hq'
  have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0]
      (fun t => inner ℝ (gradient f (γ t)) (unitNormal (gradient q (γ t)))) := by
    filter_upwards [hlevel] with t ht
    exact (hn (γ t) ht).symm
  have hzero := (hprod.congr_of_eventuallyEq he).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa only [hγ0, Function.comp_apply, add_comm] using hzero

theorem neumann_gradient_normal_formula (hq : ContDiff ℝ ∞ q) (hx : q x = c)
    (hg : gradient q x ≠ 0) (hf : ContDiffAt ℝ 2 f x)
    (hn : ∀ y, q y = c → inner ℝ (gradient f y) (unitNormal (gradient q y)) = 0) :
    inner ℝ (gradient (fun y => ‖gradient f y‖ ^ 2) x) (unitNormal (gradient q x)) =
      -2 * (fderiv ℝ (fderiv ℝ q) x) (gradient f x) (gradient f x) / ‖gradient q x‖ := by
  have ht : inner ℝ (gradient f x) (gradient q x) = 0 := by
    have h := hn x hx
    rw [unitNormal, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hg))
  have hcurv := neumann_tangent_identity hq hx hg hf hn
  rw [level_normal_tangent_form (hq.contDiffAt.of_le (by decide)) hg ht] at hcurv
  rw [inner_gradient_left]
  change directional (unitNormal (gradient q x)) (fun y => ‖gradient f y‖ ^ 2) x = _
  rw [gradient_square_derivative hf, real_inner_comm,
    gradient_differential_symmetric hf]
  rw [mul_div_assoc]
  linarith

theorem neumann_gradient_normal_nonpos (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hx : q x = c) (hg : gradient q x ≠ 0) (hf : ContDiffAt ℝ 2 f x)
    (hn : ∀ y, q y = c → inner ℝ (gradient f y) (unitNormal (gradient q y)) = 0) :
    inner ℝ (gradient (fun y => ‖gradient f y‖ ^ 2) x) (unitNormal (gradient q x)) ≤ 0 := by
  rw [neumann_gradient_normal_formula hq hx hg hf hn]
  have hh := convex_hessian_nonneg (x := x) hc univ_mem (hq.contDiffAt.of_le (by decide)) (gradient f x)
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hh) (norm_nonneg _)

end HotSpots.ClassicalPDE
