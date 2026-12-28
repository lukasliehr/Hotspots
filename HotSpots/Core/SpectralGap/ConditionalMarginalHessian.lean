import HotSpots.Core.SpectralGap.ConditionalParameterGradients

/-! The actual marginal Hessian at points where the parameter gradient
is differentiable. The rank-one variance contribution has negative sign. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ)
  {a : Space n → ℝ} {y : Space n}

def marginalHessian (A ε : ℝ) (a : Space n → ℝ) (y : Space n)
    (H : Space n →L[ℝ] Space n) : Space n →L[ℝ] Space n :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ (Space n) + mean A ε (a y) • H -
    variance A ε (a y) • (innerSL ℝ (gradient a y)).smulRight (gradient a y)

include hA in
theorem explicit_marginal_gradient_hasFDerivAt (ha : DifferentiableAt ℝ a y)
    {H : Space n →L[ℝ] Space n} (hH : HasFDerivAt (gradient a) H y) :
    HasFDerivAt (fun z => (2 : ℝ) • z + mean A ε (a z) • gradient a z)
      (marginalHessian A ε a y H) y := by
  have hm := (mean_hasDerivAt hA ε (a y)).comp_hasFDerivAt y ha.hasFDerivAt
  have hp := hm.smul hH
  have h := ((hasFDerivAt_id y).const_smul (2 : ℝ)).add hp
  convert! h using 1
  ext v
  simp [marginalHessian, ← inner_gradient_left, smul_smul, sub_eq_add_neg, add_assoc]

include hA in
theorem marginal_gradient_hasFDerivAt
    (ha : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ a z)
    {H : Space n →L[ℝ] Space n} (hH : HasFDerivAt (gradient a) H y) :
    HasFDerivAt (gradient (marginalPotential A ε a)) (marginalHessian A ε a y H) y := by
  apply (explicit_marginal_gradient_hasFDerivAt hA ε (ha.self_of_nhds) hH).congr_of_eventuallyEq
  filter_upwards [ha] with z hz
  simpa only [two_smul] using gradient_marginalPotential hA ε hz

theorem marginalHessian_quadratic (H : Space n →L[ℝ] Space n) (v : Space n) :
    inner ℝ (marginalHessian A ε a y H v) v =
      2 * ‖v‖ ^ 2 + mean A ε (a y) * inner ℝ (H v) v -
        variance A ε (a y) * (inner ℝ (gradient a y) v) ^ 2 := by
  change inner ℝ ((2 : ℝ) • v + mean A ε (a y) • H v -
    variance A ε (a y) • (inner ℝ (gradient a y) v • gradient a y)) v = _
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

end HotSpots.ConditionalKernel
