import HotSpots.Foundations.NeumannContinuousJetBounds

/-! Exponential weighting and a positive time shift of Banach-valued
heat jets, with exact first and second derivatives. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace HotSpots.HeatShift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def value (q : ℕ → ℝ → E) (lam eps t : ℝ) : E :=
  Real.exp (lam * t) • q 0 (t + eps)

def first (q : ℕ → ℝ → E) (lam eps t : ℝ) : E :=
  Real.exp (lam * t) • (lam • q 0 (t + eps) + q 1 (t + eps))

def second (q : ℕ → ℝ → E) (lam eps t : ℝ) : E :=
  Real.exp (lam * t) •
    (lam ^ 2 • q 0 (t + eps) + (2 * lam) • q 1 (t + eps) + q 2 (t + eps))

theorem value_deriv {q : ℕ → ℝ → E} {lam eps t : ℝ}
    (hq : HasDerivAt (q 0) (q 1 (t + eps)) (t + eps)) :
    HasDerivAt (value q lam eps) (first q lam eps t) t := by
  have hq' := HasDerivAt.comp_add_const t eps hq
  have he : HasDerivAt (fun r : ℝ => Real.exp (lam * r))
      (Real.exp (lam * t) * lam) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul lam).exp
  have h := he.smul hq'
  change HasDerivAt (value q lam eps)
    (Real.exp (lam * t) • q 1 (t + eps) + (Real.exp (lam * t) * lam) • q 0 (t + eps)) t at h
  have heq : first q lam eps t =
      Real.exp (lam * t) • q 1 (t + eps) + (Real.exp (lam * t) * lam) • q 0 (t + eps) := by
    simp only [first, smul_add, mul_smul]
    abel
  rw [heq]
  exact h

theorem first_deriv {q : ℕ → ℝ → E} {lam eps t : ℝ}
    (hq : ∀ k : ℕ, k ≤ 1 → HasDerivAt (q k) (q (k + 1) (t + eps)) (t + eps)) :
    HasDerivAt (first q lam eps) (second q lam eps t) t := by
  have h0 := HasDerivAt.comp_add_const t eps (hq 0 (by decide))
  have h1 := HasDerivAt.comp_add_const t eps (hq 1 (by decide))
  have he : HasDerivAt (fun r : ℝ => Real.exp (lam * r))
      (Real.exp (lam * t) * lam) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul lam).exp
  have h := he.smul ((h0.const_smul lam).add h1)
  convert h using 1
  · rfl
  · simp only [second, Pi.add_apply, Pi.smul_apply, smul_add, mul_smul, pow_two, Nat.reduceAdd]
    module

end HotSpots.HeatShift

