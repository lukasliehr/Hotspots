import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! The precise logarithmic error for the barrel's polynomial density. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Barrel

theorem log_one_sub_error {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1 / 2) :
    0 ≤ -Real.log (1 - z) - z ∧ -Real.log (1 - z) - z ≤ z ^ 2 := by
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
      HasDerivAt (fun x : ℝ => x ^ 2 + Real.log (1 - x) + x)
        (2 * x + (-1) / (1 - x) + 1) x := by
    have hlog := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log
      (by linarith [hx.2] : 1 - x ≠ 0)
    convert (((hasDerivAt_id x).pow 2).add hlog).add (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
  have hmono : MonotoneOn (fun x : ℝ => x ^ 2 + Real.log (1 - x) + x) (Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := interior_subset hx
      rw [(hd x hx').deriv]
      have hp : 0 < 1 - x := by linarith [hx'.2]
      have he : 2 * x + (-1) / (1 - x) + 1 = x * (1 - 2 * x) / (1 - x) := by
        field_simp
        ring
      rw [he]
      exact div_nonneg (mul_nonneg hx'.1 (by linarith [hx'.2])) hp.le
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 - z by linarith)
  have hu := hmono (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 2)) ⟨hz, hz₁⟩ hz
  norm_num at hu
  exact ⟨by linarith, by linarith⟩

theorem polynomial_log_error {p : ℕ} (hp : 0 < p) {v M : ℝ}
    (hv : 0 ≤ v) (hvM : v ≤ M) (hMp : 2 * M < (p : ℝ)) :
    -(M ^ 2 / (p : ℝ)) ≤ (p : ℝ) * Real.log (1 - v / p) + v ∧
      (p : ℝ) * Real.log (1 - v / p) + v ≤ 0 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hvp : v / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp').mpr (by linarith)
  have h := log_one_sub_error (div_nonneg hv hp'.le) hvp
  have hl := mul_le_mul_of_nonneg_left h.1 hp'.le
  have hu := mul_le_mul_of_nonneg_left h.2 hp'.le
  have hs : (p : ℝ) * (v / p) ^ 2 ≤ M ^ 2 / p := by
    rw [div_pow]
    have he : (p : ℝ) * (v ^ 2 / (p : ℝ) ^ 2) = v ^ 2 / p := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by nlinarith) hp'.le
  have he : (p : ℝ) * (v / p) = v := by field_simp
  constructor <;> nlinarith

theorem polynomial_density_ratio {p : ℕ} (hp : 0 < p) {v M : ℝ}
    (hv : 0 ≤ v) (hvM : v ≤ M) (hMp : 2 * M < (p : ℝ)) :
    Real.exp (-(M ^ 2 / (p : ℝ))) ≤ (1 - v / p) ^ p / Real.exp (-v) ∧
      (1 - v / p) ^ p / Real.exp (-v) ≤ 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hvp : 0 < 1 - v / (p : ℝ) := by
    have h := (div_lt_one hp').mpr (show v < (p : ℝ) by linarith)
    linarith
  have he : (1 - v / (p : ℝ)) ^ p / Real.exp (-v) =
      Real.exp ((p : ℝ) * Real.log (1 - v / p) + v) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hvp, Real.exp_neg]
    simp only [div_inv_eq_mul]
  rw [he]
  have h := polynomial_log_error hp hv hvM hMp
  exact ⟨Real.exp_le_exp.mpr h.1, Real.exp_le_one_iff.mpr h.2⟩

end HotSpots.Barrel
