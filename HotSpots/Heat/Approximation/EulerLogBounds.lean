import HotSpots.Heat.Semigroup.EulerFactors
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Logarithmic bounds and the exact exponential form of Euler factors. -/
noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Spectral

theorem log_one_add_quadratic {q : ℝ} (hq : 0 ≤ q) :
    q - q ^ 2 / 2 ≤ Real.log (1 + q) ∧ Real.log (1 + q) ≤ q := by
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2)
        (x ^ 2 / (1 + x)) x := by
    have hl := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log
      (by positivity : 1 + x ≠ 0)
    convert (hl.sub (hasDerivAt_id x)).add (((hasDerivAt_id x).pow 2).div_const 2) using 1 <;> first | rfl | (dsimp; field_simp; ring)
  have hu (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun x : ℝ => x - Real.log (1 + x)) (x / (1 + x)) x := by
    have hl := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log
      (by positivity : 1 + x ≠ 0)
    convert (hasDerivAt_id x).sub hl using 1 <;> first | rfl | (dsimp; field_simp; ring)
  have hm : MonotoneOn (fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2) (Icc 0 q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 q)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx).1).hasDerivWithinAt) ?_
    intro x hx
    exact div_nonneg (sq_nonneg x) (by linarith [(interior_subset hx).1])
  have hn : MonotoneOn (fun x : ℝ => x - Real.log (1 + x)) (Icc 0 q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 q)
      (fun x hx => (hu x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hu x (interior_subset hx).1).hasDerivWithinAt) ?_
    intro x hx
    exact div_nonneg (interior_subset hx).1 (by linarith [(interior_subset hx).1])
  have hl := hm ⟨le_rfl, hq⟩ ⟨hq, le_rfl⟩ hq
  have hr := hn ⟨le_rfl, hq⟩ ⟨hq, le_rfl⟩ hq
  norm_num at hl hr
  constructor <;> linarith

/-- The step count is n+1, including every strictly positive integer count. -/
def scalarEuler (n : ℕ) (x : ℝ) : ℝ := ((1 + x / (n + 1))⁻¹) ^ (n + 1)

theorem scalarEuler_eq_factor (n : ℕ) (x : ℝ) :
    scalarEuler n x = eulerFactor x 1 n := by
  unfold scalarEuler eulerFactor
  norm_num
  congr 3
  ring

theorem scalarEuler_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ scalarEuler n x := by
  rw [scalarEuler_eq_factor]
  exact eulerFactor_nonneg hx 1 n

theorem scalarEuler_le_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : scalarEuler n x ≤ 1 := by
  rw [scalarEuler_eq_factor]
  exact eulerFactor_le_one hx 1 n

theorem scalarEuler_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    scalarEuler n x = Real.exp (-((n : ℝ) + 1) * Real.log (1 + x / (n + 1))) := by
  unfold scalarEuler
  conv_rhs => rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl]
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), inv_pow]
  push_cast
  rfl

theorem scalarEuler_log_error (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    -x ≤ -((n : ℝ) + 1) * Real.log (1 + x / (n + 1)) ∧
      -((n : ℝ) + 1) * Real.log (1 + x / (n + 1)) ≤ -x + x ^ 2 / (2 * (n + 1)) := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  have h := log_one_add_quadratic (div_nonneg hx hp.le)
  have hl := mul_le_mul_of_nonneg_left h.1 hp.le
  have hu := mul_le_mul_of_nonneg_left h.2 hp.le
  have he : ((n : ℝ) + 1) * (x / (n + 1)) = x := by field_simp
  have hs : ((n : ℝ) + 1) * ((x / (n + 1)) ^ 2 / 2) = x ^ 2 / (2 * (n + 1)) := by
    field_simp
  constructor <;> nlinarith

end HotSpots.Spectral
