import HotSpots.Heat.Gradient.ScalarExtremum
import HotSpots.Sobolev.WeakGradient.SmoothGradient
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.TaylorIntegral

/-! At a C² spatial maximum the gradient vanishes and the actual Euclidean
Laplacian is nonpositive, by testing every coordinate line. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ} {f : Space d → ℝ} {x : Space d}

theorem line_second_derivative (hf : ContDiffAt ℝ 2 f x) (v : Space d) :
    HasDerivAt (deriv (fun t : ℝ => f (x + t • v)))
      ((fderiv ℝ (fderiv ℝ f) x) v v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hh : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hh' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa using hh.hasFDerivAt
  have h := (hh'.comp_hasDerivAt 0 hl).clm_apply (hasDerivAt_const (0 : ℝ) v)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hl.continuousAt.tendsto
  have he : deriv (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0]
      fun t => (fderiv ℝ f (x + t • v)) v := by
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with t ht
    exact (ht.differentiableAt (by norm_num)).deriv_comp_add_smul
  have h' : HasDerivAt (fun t : ℝ => (fderiv ℝ f (x + t • v)) v)
      ((fderiv ℝ (fderiv ℝ f) x) v v) 0 := by
    simpa only [Function.comp_apply, zero_smul, add_zero, map_zero, zero_add] using h
  exact h'.congr_of_eventuallyEq he

theorem maximum_hessian_nonpos (hm : IsLocalMax f x) (hf : ContDiffAt ℝ 2 f x)
    (v : Space d) : (fderiv ℝ (fderiv ℝ f) x) v v ≤ 0 := by
  have hl : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
  have hm' : IsLocalMax (fun t : ℝ => f (x + t • v)) 0 := by
    have hm0 : IsLocalMax f (x + (0 : ℝ) • v) := by simpa using hm
    exact hm0.comp_continuous (g := fun t : ℝ => x + t • v) (b := 0) hl
  have hd : DifferentiableAt ℝ (fun t : ℝ => f (x + t • v)) 0 := by
    have hf0 : DifferentiableAt ℝ f (x + (0 : ℝ) • v) := by
      simpa using hf.differentiableAt (by norm_num)
    exact hf0.comp 0 ((differentiableAt_id.smul_const v).const_add x)
  exact ScalarExtremum.second_derivative_nonpos hm' hd (line_second_derivative hf v)

theorem maximum_gradient_zero (hm : IsLocalMax f x) : gradient f x = 0 := by
  simp only [gradient, hm.fderiv_eq_zero, map_zero]

theorem maximum_laplacian_nonpos (hm : IsLocalMax f x) (hf : ContDiffAt ℝ 2 f x) :
    (Δ f) x ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_nonpos
  intro i _
  rw [iteratedFDeriv_two_apply]
  exact maximum_hessian_nonpos hm hf _

end HotSpots.ClassicalPDE
