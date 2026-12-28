import HotSpots.Core.SpectralGap.ConditionalMoments
import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-! Classical parameter gradients for the actual normalized conditional
kernel and its marginal potential. Only differentiability at the point is
used in these first derivative identities. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ)
  {a : Space n → ℝ} {y : Space n}

theorem scalar_gradient_chain {F : ℝ → ℝ} {c : ℝ}
    (hF : HasDerivAt F c (a y)) (ha : DifferentiableAt ℝ a y) :
    gradient (fun z => F (a z)) y = c • gradient a y := by
  have hd := hF.comp_hasFDerivAt y ha.hasFDerivAt
  simp only [Function.comp_def] at hd
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left, hd.fderiv]
  rfl

include hA in
theorem gradient_log_partition (ha : DifferentiableAt ℝ a y) :
    gradient (fun z => Real.log (partition A ε (a z))) y =
      (-mean A ε (a y)) • gradient a y :=
  scalar_gradient_chain (log_partition_hasDerivAt hA ε (a y)) ha

include hA in
theorem gradient_mean (ha : DifferentiableAt ℝ a y) :
    gradient (fun z => mean A ε (a z)) y =
      (-variance A ε (a y)) • gradient a y :=
  scalar_gradient_chain (mean_hasDerivAt hA ε (a y)) ha

include hA in
theorem gradient_rho (ha : DifferentiableAt ℝ a y) (x : ℝ) :
    gradient (fun z => rho A ε (a z) x) y =
      (-(x - mean A ε (a y)) * rho A ε (a y) x) • gradient a y :=
  scalar_gradient_chain (rho_hasDerivAt hA ε (a y) x) ha

def marginalPotential (A ε : ℝ) (a : Space n → ℝ) (y : Space n) : ℝ :=
  ‖y‖ ^ 2 - Real.log (partition A ε (a y))

include hA in
theorem marginalPotential_hasFDerivAt (ha : DifferentiableAt ℝ a y) :
    HasFDerivAt (marginalPotential A ε a)
      (2 • innerSL ℝ y + mean A ε (a y) • fderiv ℝ a y) y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub
    ((log_partition_hasDerivAt hA ε (a y)).comp_hasFDerivAt y ha.hasFDerivAt)
  convert! h using 1
  ext v
  simp

include hA in
theorem gradient_marginalPotential (ha : DifferentiableAt ℝ a y) :
    gradient (marginalPotential A ε a) y = 2 • y + mean A ε (a y) • gradient a y := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, (marginalPotential_hasFDerivAt hA ε ha).fderiv]
  simp [two_smul, inner_add_left, real_inner_smul_left, inner_gradient_left]

include hA in
theorem gradient_log_partition_bound (ha : DifferentiableAt ℝ a y) {G : ℝ}
    (hG : ‖gradient a y‖ ≤ G) :
    ‖gradient (fun z => Real.log (partition A ε (a z))) y‖ ≤ A * G := by
  rw [gradient_log_partition hA ε ha, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mean_nonneg hA ε (a y))]
  exact mul_le_mul (mean_le hA ε (a y)) hG (norm_nonneg _) hA.le

end HotSpots.ConditionalKernel
