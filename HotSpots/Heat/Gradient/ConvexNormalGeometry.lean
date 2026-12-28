import HotSpots.Heat.Approximation.ConvexSupportingGradient
import HotSpots.Heat.Approximation.RegularLevelGraph
import HotSpots.Heat.Gradient.ScalarExtremum

/-! Supporting normals, an inner-ball lower bound, and the inward normal
curve at a regular convex level. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.ConvexExhaustion
open NormalCoordinates
variable {d : ℕ} {q : Space d → ℝ} {c : ℝ} {x a : Space d} {r : ℝ}

theorem normal_support (hc : ConvexOn ℝ univ q) (hd : Differentiable ℝ q)
    (hx : q x = c) {y : Space d} (hy : q y < c) :
    inner ℝ (unitNormal (gradient q x)) (y - x) ≤ 0 := by
  have hs := supporting_gradient hc hd x y
  rw [unitNormal, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (by linarith)

theorem normal_inner_ball (hc : ConvexOn ℝ univ q) (hd : Differentiable ℝ q)
    (hx : q x = c) (hg : gradient q x ≠ 0) (hr : 0 < r)
    (hi : Metric.ball a r ⊆ {y | q y < c}) :
    r ≤ inner ℝ (x - a) (unitNormal (gradient q x)) := by
  let n := unitNormal (gradient q x)
  have hn : ‖n‖ = 1 := unitNormal_norm hg
  have hs : IsClosed {y : Space d | inner ℝ n (y - x) ≤ 0} :=
    isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  have hb : Metric.closedBall a r ⊆ {y : Space d | inner ℝ n (y - x) ≤ 0} := by
    rw [← closure_ball a hr.ne']
    exact closure_minimal (fun y hy => normal_support hc hd hx (hi hy)) hs
  have hy : a + r • n ∈ Metric.closedBall a r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, hn, mul_one]
  have ht := hb hy
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  change inner ℝ n (a + r • n - x) ≤ 0 at ht
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, hnn, mul_one] at ht
  rw [real_inner_comm, inner_sub_right]
  linarith

theorem inward_normal_derivative (hd : DifferentiableAt ℝ q x)
    (hg : gradient q x ≠ 0) :
    HasDerivAt (fun t : ℝ => q (x - t • unitNormal (gradient q x))) (-‖gradient q x‖) 0 := by
  have hp : HasDerivAt (fun t : ℝ => x - t • unitNormal (gradient q x))
      (-unitNormal (gradient q x)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitNormal (gradient q x))).const_sub x
  have hq : HasFDerivAt q (fderiv ℝ q x) (x - (0 : ℝ) • unitNormal (gradient q x)) := by
    simpa using hd.hasFDerivAt
  have ht := hq.comp_hasDerivAt 0 hp
  change HasDerivAt (fun t : ℝ => q (x - t • unitNormal (gradient q x)))
    ((fderiv ℝ q x) (-unitNormal (gradient q x))) 0 at ht
  rw [map_neg, ← inner_gradient_left, inner_unitNormal hg] at ht
  exact ht

theorem inward_normal_inside (hd : DifferentiableAt ℝ q x)
    (hx : q x = c) (hg : gradient q x ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), q (x - t • unitNormal (gradient q x)) < c := by
  have ht := ScalarExtremum.eventually_lt_right (inward_normal_derivative hd hg).hasDerivWithinAt
    (neg_neg_of_pos (norm_pos_iff.mpr hg))
  simpa only [zero_smul, sub_zero, hx] using ht

theorem boundary_max_normal_nonneg {f : Space d → ℝ}
    (hq : DifferentiableAt ℝ q x) (hx : q x = c) (hg : gradient q x ≠ 0)
    (hf : DifferentiableAt ℝ f x)
    (hm : ∀ y, q y < c → f y ≤ f x) :
    0 ≤ inner ℝ (gradient f x) (unitNormal (gradient q x)) := by
  have hp : HasDerivAt (fun t : ℝ => x - t • unitNormal (gradient q x))
      (-unitNormal (gradient q x)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitNormal (gradient q x))).const_sub x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x - (0 : ℝ) • unitNormal (gradient q x)) := by
    simpa using hf.hasFDerivAt
  have ht := ScalarExtremum.right_max_derivative_nonpos (hf'.comp_hasDerivAt 0 hp).hasDerivWithinAt
    ((inward_normal_inside hq hx hg).mono (fun t ht => by simpa using hm _ ht))
  rw [map_neg, ← inner_gradient_left] at ht
  linarith

end HotSpots.ConvexExhaustion
