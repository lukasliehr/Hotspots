import HotSpots.Core.Potential.GradientDerivativeTransport

/-! Assembly of finitely many scalar linear maps into a Euclidean-valued map. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace HotSpots.EuclideanAssembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

def assemble (A : Fin d → E →L[ℝ] ℝ) : E →L[ℝ] Space d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi A)

@[simp] theorem assemble_apply (A : Fin d → E →L[ℝ] ℝ) (v : E) (i : Fin d) :
    assemble A v i = A i v := rfl

theorem assemble_sub (A B : Fin d → E →L[ℝ] ℝ) :
    assemble (fun i => A i - B i) = assemble A - assemble B := by
  ext v i
  rfl

theorem hasFDerivAt {f : Fin d → E → ℝ} {A : Fin d → E →L[ℝ] ℝ} {x : E}
    (h : ∀ i, HasFDerivAt (f i) (A i) x) :
    HasFDerivAt (fun z => WithLp.toLp 2 (fun i : Fin d => f i z)) (assemble A) x := by
  have hp := hasFDerivAt_pi.mpr h
  have hc := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x hp
  change HasFDerivAt (fun z => WithLp.toLp 2 (fun i : Fin d => f i z)) (assemble A) x at hc
  exact hc

theorem norm_assemble_le {A : Fin d → E →L[ℝ] ℝ} {c : Fin d → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hA : ∀ i, ‖A i‖ ≤ c i) :
    ‖assemble A‖ ≤ Real.sqrt (∑ i : Fin d, c i ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i : Fin d, (c i * ‖v‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hc i) (norm_nonneg _))).mpr
      exact (A i).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))
    _ = _ := by simp only [mul_pow, Finset.sum_mul]

theorem norm_assemble_le_mul {A : Fin d → E →L[ℝ] ℝ} {c : Fin d → ℝ} {δ : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hδ : 0 ≤ δ) (hA : ∀ i, ‖A i‖ ≤ c i * δ) :
    ‖assemble A‖ ≤ Real.sqrt (∑ i : Fin d, c i ^ 2) * δ := by
  have h := norm_assemble_le (fun i => mul_nonneg (hc i) hδ) hA
  simpa only [mul_pow, ← Finset.sum_mul,
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hδ] using h

end HotSpots.EuclideanAssembly
