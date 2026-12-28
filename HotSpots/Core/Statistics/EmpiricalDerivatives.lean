import HotSpots.Core.Statistics.ExcessRegularity
import HotSpots.Core.Statistics.VectorClipping
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! Exact first derivatives of empirical statistics in the original Euclidean coordinates. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators ContDiff

namespace HotSpots.Empirical

variable {n : ℕ}

def coordinate (i : Fin n) : Space n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i

@[simp] theorem coordinate_apply (i : Fin n) (y : Space n) : coordinate i y = y i := rfl

def average (ψ : ℝ → ℝ) (y : Space n) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ψ (y i)

def linearAverage (c : Fin n → ℝ) : Space n →L[ℝ] ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, c i • coordinate i

theorem linearAverage_apply (c : Fin n → ℝ) (v : Space n) :
    linearAverage c v = (n : ℝ)⁻¹ * ∑ i : Fin n, c i * v i := by
  simp [linearAverage]

theorem average_hasFDerivAt {ψ : ℝ → ℝ} {c : Fin n → ℝ} {y : Space n}
    (hψ : ∀ i, HasDerivAt ψ (c i) (y i)) :
    HasFDerivAt (average ψ) (linearAverage c) y := by
  have hi (i : Fin n) : HasFDerivAt (fun z : Space n => ψ (z i)) (c i • coordinate i) y := by
    simpa only [Function.comp_def, coordinate_apply] using
      (hψ i).comp_hasFDerivAt y (coordinate i).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  unfold average
  simpa only [linearAverage, smul_eq_mul] using hs.fun_const_smul (n : ℝ)⁻¹

theorem average_contDiff {ψ : ℝ → ℝ} {k : ℕ∞ω} (hψ : ContDiff ℝ k ψ) :
    ContDiff ℝ k (average (n := n) ψ) := by
  unfold average
  fun_prop

theorem gradient_average_of_hasDerivAt {ψ : ℝ → ℝ} {c : Fin n → ℝ} {y : Space n}
    (hψ : ∀ i, HasDerivAt ψ (c i) (y i)) :
    gradient (average ψ) y = WithLp.toLp 2 (fun i : Fin n => c i / n) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, (average_hasFDerivAt hψ).fderiv, linearAverage_apply]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, div_eq_mul_inv,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem gradient_average_apply {ψ : ℝ → ℝ} {y : Space n}
    (hψ : ∀ i, DifferentiableAt ℝ ψ (y i)) (i : Fin n) :
    gradient (average ψ) y i = deriv ψ (y i) / n := by
  rw [gradient_average_of_hasDerivAt (fun i => (hψ i).hasDerivAt)]

theorem gradient_average {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) :
    gradient (average (n := n) ψ) = fun y => WithLp.toLp 2 (fun i : Fin n => deriv ψ (y i) / n) := by
  funext y
  exact gradient_average_of_hasDerivAt (fun i => (hψ (y i)).hasDerivAt)

theorem average_excess (y : Space n) : average Clipping.excess y = Clipping.excessAverage y := by
  simp only [average, Clipping.excessAverage, div_eq_mul_inv, mul_comm]

end HotSpots.Empirical
