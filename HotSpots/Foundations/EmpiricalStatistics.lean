import HotSpots.Foundations.EmpiricalExcessHessian
import HotSpots.Foundations.EmpiricalGradientLipschitz

/-! The complete empirical derivative formulas and dimension bounds.
Blueprint: `lem:hcalc`.
-/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff

namespace HotSpots.Empirical

variable {n : ℕ}

/-- Differentiating the i-th gradient coordinate in the j-th coordinate direction. -/
theorem second_partial {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {c : Fin n → ℝ} {y : Space n} (hc : ∀ i, HasDerivAt (deriv ψ) (c i) (y i))
    (i j : Fin n) :
    fderiv ℝ (fun z => gradient (average ψ) z i) y (EuclideanSpace.single j 1) =
      if i = j then c i / n else 0 := by
  have h := (coordinate i).hasFDerivAt.comp y (gradient_hasFDerivAt hψ hc)
  have h' : HasFDerivAt (fun z => gradient (average ψ) z i)
      ((coordinate i).comp (diagonal (fun i => c i / n))) y := by
    simpa only [Function.comp_def, coordinate_apply] using h
  rw [h'.fderiv]
  change diagonal (fun i => c i / n) (EuclideanSpace.single j 1) i = _
  rw [← (gradient_hasFDerivAt hψ hc).fderiv]
  exact hessian_matrix hψ hc i j

theorem smooth_statistics {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hn : 0 < n)
    {L M : ℝ} (hL : ∀ r, |deriv ψ r| ≤ L) (hM : ∀ r, |deriv (deriv ψ) r| ≤ M) :
    ContDiff ℝ 2 (average (n := n) ψ) ∧ ∀ y : Space n,
      (∀ i, gradient (average ψ) y i = deriv ψ (y i) / n) ∧
      (∀ i j, fderiv ℝ (fun z => gradient (average ψ) z i) y (EuclideanSpace.single j 1) =
        if i = j then deriv (deriv ψ) (y i) / n else 0) ∧
      ‖gradient (average ψ) y‖ ≤ L / Real.sqrt n ∧
      ‖fderiv ℝ (gradient (average ψ)) y‖ ≤ M / n := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  refine ⟨average_contDiff hψ, fun y => ?_⟩
  refine ⟨gradient_average_apply (fun i => hd (y i)),
    second_partial hd (fun i => (hd' (y i)).hasDerivAt), ?_, ?_⟩
  · exact gradient_bound hn (fun i => hd (y i)) ((abs_nonneg _).trans (hL 0)) (fun i => hL (y i))
  · exact smooth_hessian_bound hψ ((abs_nonneg _).trans (hM 0)) hM y

theorem square_excess_ball_bounds {y : Space n} (hn : 0 < n) (hy : ‖y‖ ≤ 2 * Real.sqrt n) :
    ‖gradient (average (fun r : ℝ => r ^ 2)) y‖ ≤ 4 / Real.sqrt n ∧
      ‖gradient (average Clipping.excess) y‖ ≤ 4 / Real.sqrt n := by
  constructor
  · convert square_gradient_bound hn hy using 1; norm_num
  · convert excess_gradient_bound hn hy using 1; norm_num

/-- The operator bound also holds at every point where the Hessian exists.
Existence outside the null break hyperplanes is proved separately below. -/
theorem excess_hessian_norm_bound (y : Space n) :
    ‖fderiv ℝ (gradient (average Clipping.excess)) y‖ ≤ 2 / n := by
  have h := norm_fderiv_le_of_lipschitz ℝ (excess_gradient_lipschitz (n := n)) (x₀ := y)
  simpa only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast] using h

theorem square_excess_hessian_bounds :
    (∀ y : Space n, ‖fderiv ℝ (gradient (average (fun r : ℝ => r ^ 2))) y‖ ≤ 2 / n) ∧
      (∀ᵐ y : Space n ∂volume, DifferentiableAt ℝ (gradient (average Clipping.excess)) y ∧
        ‖fderiv ℝ (gradient (average Clipping.excess)) y‖ ≤ 2 / n) :=
  ⟨square_hessian_bound, excess_ae_hessian_bound⟩

end HotSpots.Empirical
