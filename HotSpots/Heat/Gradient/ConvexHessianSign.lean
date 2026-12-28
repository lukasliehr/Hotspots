import HotSpots.Heat.Gradient.SpatialExtremum
import HotSpots.Heat.Gradient.GradientDifferential

/-! Convexity makes the centered second difference nonnegative. The second
derivative test then gives the sign of every Hessian quadratic form. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ} {f : Space d → ℝ} {x : Space d} {U : Set (Space d)}

theorem convex_centered_difference (hc : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x) (v : Space d) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ f (x + t • v) + f (x - t • v) - 2 * f x := by
  have hp : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun t : ℝ => x + t • v) 0 by fun_prop).tendsto
  have hm : Tendsto (fun t : ℝ => x - t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun t : ℝ => x - t • v) 0 by fun_prop).tendsto
  filter_upwards [hp.eventually hU, hm.eventually hU] with t ht ht'
  have he : (1 / 2 : ℝ) • (x + t • v) + (1 / 2 : ℝ) • (x - t • v) = x := by module
  have hh := hc.2 ht ht' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [he] at hh
  simp only [smul_eq_mul] at hh
  linarith

theorem convex_hessian_nonneg (hc : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x)
    (hf : ContDiffAt ℝ 2 f x) (v : Space d) :
    0 ≤ (fderiv ℝ (fderiv ℝ f) x) v v := by
  let P : ℝ → ℝ := fun t => f (x + t • v)
  let M : ℝ → ℝ := fun t => f (x - t • v)
  let Z : ℝ → ℝ := fun t => P t + M t - 2 * f x
  have hp : ContDiffAt ℝ 2 P 0 := by
    have hx0 : ContDiffAt ℝ 2 f (x + (0 : ℝ) • v) := by simpa using hf
    exact hx0.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hm : ContDiffAt ℝ 2 M 0 := by
    have hx0 : ContDiffAt ℝ 2 f (x - (0 : ℝ) • v) := by simpa using hf
    exact hx0.comp 0 (contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const))
  have hz : ContDiffAt ℝ 2 Z 0 := (hp.add hm).sub contDiffAt_const
  have hP := line_second_derivative hf v
  have hM : HasDerivAt (deriv M) ((fderiv ℝ (fderiv ℝ f) x) v v) 0 := by
    simpa only [smul_neg, ← sub_eq_add_neg, map_neg, neg_apply, neg_neg, M]
      using line_second_derivative hf (-v)
  have he : deriv Z =ᶠ[𝓝 0] fun t => deriv P t + deriv M t := by
    filter_upwards [hp.eventually (by norm_num), hm.eventually (by norm_num)] with t ht ht'
    dsimp only [Z]
    rw [deriv_sub_const, deriv_fun_add (ht.differentiableAt (by norm_num)) (ht'.differentiableAt (by norm_num))]
  have hZ : HasDerivAt (deriv Z) (2 * (fderiv ℝ (fderiv ℝ f) x) v v) 0 := by
    have hh := hP.add hM
    change HasDerivAt (fun t => deriv P t + deriv M t)
      ((fderiv ℝ (fderiv ℝ f) x) v v + (fderiv ℝ (fderiv ℝ f) x) v v) 0 at hh
    rw [← two_mul] at hh
    exact hh.congr_of_eventuallyEq he
  have hn : IsLocalMax (fun t => -Z t) 0 := by
    filter_upwards [convex_centered_difference hc hU v] with t ht
    change -(P t + M t - 2 * f x) ≤ -(P 0 + M 0 - 2 * f x)
    simp only [P, M, zero_smul, add_zero, sub_zero]
    linarith
  have hN : HasDerivAt (deriv (fun t => -Z t)) (-(2 * (fderiv ℝ (fderiv ℝ f) x) v v)) 0 := by
    apply hZ.neg.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t => deriv.fun_neg)
  have hs := ScalarExtremum.second_derivative_nonpos hn ((hz.differentiableAt (by norm_num)).neg) hN
  linarith

theorem convex_gradient_differential_nonneg (hc : ConvexOn ℝ U f) (hU : U ∈ 𝓝 x)
    (hf : ContDiffAt ℝ 2 f x) (v : Space d) :
    0 ≤ inner ℝ ((fderiv ℝ (gradient f) x) v) v := by
  rw [gradient_differential_inner hf]
  exact convex_hessian_nonneg hc hU hf v

end HotSpots.ClassicalPDE
