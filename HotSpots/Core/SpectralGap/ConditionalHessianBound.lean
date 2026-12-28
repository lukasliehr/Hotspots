import HotSpots.Core.SpectralGap.ConditionalMarginalHessian
import HotSpots.Core.SpectralGap.QuadraticOperatorBounds

/-! The quantitative marginal Hessian lower bound, using the proved
conditional mean and variance bounds and the actual operator norms. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ)
  {a : Space n → ℝ} {y : Space n}

include hA in
theorem marginalHessian_lower {H : Space n →L[ℝ] Space n} {L G : ℝ}
    (hH : ‖H‖ ≤ L) (hg : ‖gradient a y‖ ≤ G) (v : Space n) :
    (2 - A * L - A ^ 2 * G ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ (marginalHessian A ε a y H v) v := by
  have hL : 0 ≤ L := (norm_nonneg H).trans hH
  have hm0 := mean_nonneg hA ε (a y)
  have hmA := mean_le hA ε (a y)
  have hvA := variance_le hA ε (a y)
  have hlin : -A * L * ‖v‖ ^ 2 ≤ mean A ε (a y) * inner ℝ (H v) v := by
    calc
      _ ≤ mean A ε (a y) * (-L * ‖v‖ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hmA (mul_nonneg hL (sq_nonneg ‖v‖))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (operator_inner_lower H hH v) hm0
  have hrank : variance A ε (a y) * (inner ℝ (gradient a y) v) ^ 2 ≤
      A ^ 2 * (G ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul hvA (inner_square_upper (gradient a y) hg v) (sq_nonneg _) (sq_nonneg A)
  rw [marginalHessian_quadratic]
  nlinarith

include hA in
theorem marginalHessian_dimension_lower {H : Space n →L[ℝ] Space n} (K₁ K₂ : ℝ)
    (hH : ‖H‖ ≤ K₂ / n) (hg : ‖gradient a y‖ ≤ K₁ / Real.sqrt n) (v : Space n) :
    (2 - (A * K₂ + A ^ 2 * K₁ ^ 2) / n) * ‖v‖ ^ 2 ≤
      inner ℝ (marginalHessian A ε a y H v) v := by
  have h := marginalHessian_lower hA ε hH hg v
  have he : 2 - A * (K₂ / n) - A ^ 2 * (K₁ / Real.sqrt n) ^ 2 =
      2 - (A * K₂ + A ^ 2 * K₁ ^ 2) / n := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rwa [he] at h

include hA in
theorem marginal_hessian_dimension_lower
    (ha : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ a z)
    (hda : DifferentiableAt ℝ (gradient a) y) (K₁ K₂ : ℝ)
    (hH : ‖fderiv ℝ (gradient a) y‖ ≤ K₂ / n)
    (hg : ‖gradient a y‖ ≤ K₁ / Real.sqrt n) (v : Space n) :
    (2 - (A * K₂ + A ^ 2 * K₁ ^ 2) / n) * ‖v‖ ^ 2 ≤
      inner ℝ (fderiv ℝ (gradient (marginalPotential A ε a)) y v) v := by
  rw [(marginal_gradient_hasFDerivAt hA ε ha hda.hasFDerivAt).fderiv]
  exact marginalHessian_dimension_lower hA ε K₁ K₂ hH hg v

end HotSpots.ConditionalKernel
