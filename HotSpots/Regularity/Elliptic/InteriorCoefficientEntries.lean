import HotSpots.Regularity.BoundaryH2.InteriorPDEData

/-! Scalar matrix entries inherit the original C1 bounds. The normal
diagonal entry is bounded away from zero by actual ellipticity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles

theorem interiorBox_bounded (n : ℕ) (R : ℝ) : Bornology.IsBounded (interiorBox n R) := box_bounded _ _
theorem interiorBox_nonempty {n : ℕ} {R : ℝ} (hR : 0 < R) : (interiorBox n R).Nonempty :=
  box_nonempty (fun _ => by linarith)

end HotSpots.Rectangles

namespace HotSpots.InteriorPDE
open Rectangles BoundaryEnergy
variable {n : ℕ} {R : ℝ}

def entryFunctional (i j : Fin (n + 1)) :
    (Space (n + 1) →L[ℝ] Space (n + 1)) →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.single i 1)).comp
    (ContinuousLinearMap.apply ℝ (Space (n + 1)) (EuclideanSpace.single j 1))

theorem entryFunctional_norm_le (i j : Fin (n + 1)) : ‖entryFunctional i j‖ ≤ 1 := by
  apply (entryFunctional i j).opNorm_le_bound zero_le_one
  intro T
  change ‖inner ℝ (EuclideanSpace.single i 1) (T (EuclideanSpace.single j 1))‖ ≤ 1 * ‖T‖
  have h₁ := norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)) (T (EuclideanSpace.single j 1))
  have h₂ := T.le_opNorm (EuclideanSpace.single j 1)
  simp only [coordinate_norm_one, one_mul, mul_one] at h₁ h₂ ⊢
  exact h₁.trans h₂

def Coefficients.entry (A : Coefficients n R) (i j : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  inner ℝ (EuclideanSpace.single i 1) (A.matrix x (EuclideanSpace.single j 1))

theorem Coefficients.entry_regular (A : Coefficients n R) (i j : Fin (n + 1)) :
    ContDiffOn ℝ 1 (A.entry i j) (interiorBox n R) := by
  change ContDiffOn ℝ 1 (entryFunctional i j ∘ A.matrix) (interiorBox n R)
  exact (entryFunctional i j).contDiff.comp_contDiffOn A.regular

theorem Coefficients.entry_bound (A : Coefficients n R) (i j : Fin (n + 1))
    {x : Space (n + 1)} (hx : x ∈ interiorBox n R) : ‖A.entry i j x‖ ≤ A.bound := by
  have hb := (entryFunctional i j).le_opNorm (A.matrix x)
  change ‖A.entry i j x‖ ≤ ‖entryFunctional i j‖ * ‖A.matrix x‖ at hb
  exact hb.trans ((mul_le_mul (entryFunctional_norm_le i j) (A.bounded x hx)
    (norm_nonneg (A.matrix x)) zero_le_one).trans_eq (one_mul _))

theorem Coefficients.entry_fderiv (A : Coefficients n R) (i j : Fin (n + 1))
    {x : Space (n + 1)} (hx : x ∈ interiorBox n R) :
    fderiv ℝ (A.entry i j) x = (entryFunctional i j).comp (fderiv ℝ A.matrix x) := by
  change fderiv ℝ (entryFunctional i j ∘ A.matrix) x = _
  exact ((entryFunctional i j).hasFDerivAt.comp x
    ((A.regular.differentiableOn (by norm_num) x hx).differentiableAt
      ((interiorBox_open n R).mem_nhds hx)).hasFDerivAt).fderiv

theorem Coefficients.entry_gradient_bound (A : Coefficients n R) (i j : Fin (n + 1))
    {x : Space (n + 1)} (hx : x ∈ interiorBox n R) : ‖gradient (A.entry i j) x‖ ≤ A.derivBound := by
  have hg : ‖gradient (A.entry i j) x‖ = ‖fderiv ℝ (A.entry i j) x‖ :=
    (InnerProductSpace.toDual ℝ (Space (n + 1))).symm.norm_map _
  rw [hg, A.entry_fderiv i j hx]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (entryFunctional_norm_le i j) (A.deriv_bounded x hx)
      (norm_nonneg (fderiv ℝ A.matrix x)) zero_le_one).trans_eq (one_mul _))

theorem Coefficients.diagonal_lower (A : Coefficients n R) (i : Fin (n + 1))
    {x : Space (n + 1)} (hx : x ∈ interiorBox n R) : A.ellipticity ≤ A.entry i i x := by
  change A.ellipticity ≤ inner ℝ (EuclideanSpace.single i 1) (A.matrix x (EuclideanSpace.single i 1))
  simpa only [coordinate_norm_one, one_pow, mul_one, real_inner_comm] using
    A.elliptic x hx (EuclideanSpace.single i 1)

end HotSpots.InteriorPDE
