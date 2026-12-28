import HotSpots.Core.Statistics.EmpiricalDerivatives

/-! The empirical Hessian is an actual diagonal continuous linear map. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators ContDiff

namespace HotSpots.Empirical

variable {n : ℕ}

def diagonal (c : Fin n → ℝ) : Space n →L[ℝ] Space n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => c i • coordinate i))

@[simp] theorem diagonal_apply (c : Fin n → ℝ) (v : Space n) (i : Fin n) :
    diagonal c v i = c i * v i := rfl

theorem diagonal_norm_le {c : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) :
    ‖diagonal c‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have h : ‖diagonal c v‖ ≤ ‖C • v‖ := by
    apply Clipping.norm_le_of_abs_apply_le
    intro i
    change |c i * v i| ≤ |C * v i|
    rw [abs_mul, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using h

theorem gradient_hasFDerivAt {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {c : Fin n → ℝ} {y : Space n} (hc : ∀ i, HasDerivAt (deriv ψ) (c i) (y i)) :
    HasFDerivAt (gradient (average ψ)) (diagonal (fun i => c i / n)) y := by
  rw [gradient_average hψ]
  have hi (i : Fin n) : HasFDerivAt (fun z : Space n => deriv ψ (z i) / n)
      ((c i / n) • coordinate i) y := by
    simpa only [Function.comp_def, coordinate_apply] using
      ((hc i).div_const (n : ℝ)).comp_hasFDerivAt y (coordinate i).hasFDerivAt
  have hp := hasFDerivAt_pi.mpr hi
  have h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp y hp
  change HasFDerivAt (fun z : Space n => WithLp.toLp 2 (fun i : Fin n => deriv ψ (z i) / n))
    (diagonal (fun i => c i / n)) y at h
  exact h

theorem hessian_apply {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {c : Fin n → ℝ} {y : Space n} (hc : ∀ i, HasDerivAt (deriv ψ) (c i) (y i))
    (v : Space n) (i : Fin n) :
    fderiv ℝ (gradient (average ψ)) y v i = c i / n * v i := by
  rw [(gradient_hasFDerivAt hψ hc).fderiv, diagonal_apply]

theorem hessian_matrix {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {c : Fin n → ℝ} {y : Space n} (hc : ∀ i, HasDerivAt (deriv ψ) (c i) (y i))
    (i j : Fin n) :
    fderiv ℝ (gradient (average ψ)) y (EuclideanSpace.single j 1) i =
      if i = j then c i / n else 0 := by
  rw [hessian_apply hψ hc]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

theorem hessian_bound {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {c : Fin n → ℝ} {y : Space n} (hc : ∀ i, HasDerivAt (deriv ψ) (c i) (y i))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i, |c i| ≤ M) :
    ‖fderiv ℝ (gradient (average ψ)) y‖ ≤ M / n := by
  rw [(gradient_hasFDerivAt hψ hc).fderiv]
  apply diagonal_norm_le (div_nonneg hM (Nat.cast_nonneg n))
  intro i
  simp only [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  exact div_le_div_of_nonneg_right (hb i) (Nat.cast_nonneg n)

theorem smooth_hessian_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ r, |deriv (deriv ψ) r| ≤ M) (y : Space n) :
    ‖fderiv ℝ (gradient (average ψ)) y‖ ≤ M / n :=
  hessian_bound (hψ.differentiable (by norm_num))
    (fun i => (hψ.differentiable_deriv_two (y i)).hasDerivAt) hM (fun i => hb (y i))

end HotSpots.Empirical
