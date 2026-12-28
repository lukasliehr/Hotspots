import HotSpots.Definitions
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Actual coefficients for finite reflection extension, obtained by inverting
the finite Vandermonde matrix at the distinct nodes -1,...,-m. -/
noncomputable section
set_option autoImplicit false
open Matrix

namespace HotSpots.FiniteReflection

def node {m : ℕ} (j : Fin m) : ℝ := -((j.val : ℝ) + 1)

theorem node_injective (m : ℕ) : Function.Injective (@node m) := by
  intro i j hij
  apply Fin.ext
  have he : (i.val : ℝ) = j.val := by dsimp only [node] at hij; linarith
  exact_mod_cast he

def matrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := (Matrix.vandermonde (@node m)).transpose

theorem matrix_det_ne_zero (m : ℕ) : (matrix m).det ≠ 0 := by
  rw [matrix, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (node_injective m)

def coefficient (m : ℕ) : Fin m → ℝ := (matrix m)⁻¹ *ᵥ (fun _ => 1)

theorem moments (m : ℕ) (q : Fin m) : ∑ j : Fin m, coefficient m j * node j ^ q.val = 1 := by
  have he : matrix m *ᵥ coefficient m = (fun _ => 1) := by
    rw [coefficient, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (matrix_det_ne_zero m)),
      Matrix.one_mulVec]
  have h := congrFun he q
  simpa only [Matrix.mulVec, dotProduct, matrix, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm] using h

theorem moments_nat {m q : ℕ} (hq : q < m) :
    ∑ j : Fin m, coefficient m j * (-((j.val : ℝ) + 1)) ^ q = 1 := moments m ⟨q, hq⟩

theorem sum_coefficients {m : ℕ} (hm : 0 < m) : ∑ j : Fin m, coefficient m j = 1 := by
  simpa only [pow_zero, mul_one] using moments m ⟨0, hm⟩

theorem jet_matching {m q : ℕ} (hq : q < m) (A : ℝ) :
    ∑ j : Fin m, coefficient m j * node j ^ q * A = A := by
  rw [← Finset.sum_mul, moments m ⟨q, hq⟩, one_mul]

end HotSpots.FiniteReflection
