import HotSpots.Barrel.OuterTrace.BarrelExponentialCalculus

/-! Exact bounds for the exponential barrier on the entire barrel closure. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots.Barrel

theorem fiber_norm_le_on_closure {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}
    {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C) {z : Space (k + p)}
    (hz : z ∈ closure (domain p D R)) : ‖fiberMap k p z‖ ≤ (C : ℝ) := by
  apply closure_minimal (t := {z : Space (k + p) | ‖fiberMap k p z‖ ≤ (C : ℝ)}) _ _ hz
  · intro z hz
    exact hz.2.le.trans (hbound _ hz.1)
  · exact isClosed_le (fiberMap k p).continuous.norm continuous_const

theorem exponentialBarrier_bounds {p : ℕ} (hp : 0 < p)
    {T c : ℝ} (hc : 0 ≤ c) {w : Space p} (hw : ‖w‖ ^ 2 ≤ 2 * T * p) :
    1 ≤ exponentialBarrier p T c w ∧ exponentialBarrier p T c w ≤ Real.exp (c * T) := by
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [exponentialBarrier_eq hp]
  have he0 : 0 ≤ c * (2 * T * p - ‖w‖ ^ 2) / (2 * p) :=
    div_nonneg (mul_nonneg hc (sub_nonneg.mpr hw)) (by positivity)
  have he1 : c * (2 * T * p - ‖w‖ ^ 2) / (2 * p) ≤ c * T := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * p)).mpr
    nlinarith [mul_nonneg hc (sq_nonneg ‖w‖)]
  exact ⟨Real.one_le_exp_iff.mpr he0, Real.exp_le_exp.mpr he1⟩

theorem exponentialBarrier_residual {p : ℕ} (hp : 0 < p)
    {T c L lam : ℝ} (hL : 0 ≤ L) (hc : L + 1 < c)
    (hlarge : 2 * c ^ 2 * T / p ≤ c - L - 1) (hlam : lam ≤ L)
    {w : Space p} (hw : ‖w‖ ^ 2 ≤ 2 * T * p) :
    1 ≤ -(Δ (exponentialBarrier p T c)) w - lam * exponentialBarrier p T c w := by
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hc0 : 0 ≤ c := by linarith
  have hcoef : c ^ 2 * ‖w‖ ^ 2 / (p : ℝ) ^ 2 ≤ 2 * c ^ 2 * T / p := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hpr) hpr).mpr
    have hm := mul_le_mul_of_nonneg_left hw
      (mul_nonneg (sq_nonneg c) hpr.le)
    nlinarith
  have hq : 1 ≤ c - lam - c ^ 2 * ‖w‖ ^ 2 / (p : ℝ) ^ 2 := by linarith
  have hb := (exponentialBarrier_bounds hp hc0 hw).1
  rw [exponentialBarrier_laplacian hp]
  nlinarith [mul_le_mul hq hb (by norm_num : (0 : ℝ) ≤ 1)
    (by linarith : 0 ≤ c - lam - c ^ 2 * ‖w‖ ^ 2 / (p : ℝ) ^ 2)]

theorem barrel_exponentialBarrier_bounds {k p : ℕ} (hp : 0 < p)
    {D : Set (Space k)} {R : Space k → ℝ} {C : ℝ≥0}
    (hbound : ∀ x ∈ D, R x ≤ C) {T c : ℝ} (hc : 0 ≤ c)
    (hCT : (C : ℝ) ^ 2 ≤ 2 * T * p)
    {z : Space (k + p)} (hz : z ∈ closure (domain p D R)) :
    1 ≤ fiberFunction (exponentialBarrier p T c) z ∧
      fiberFunction (exponentialBarrier p T c) z ≤ Real.exp (c * T) :=
  exponentialBarrier_bounds hp hc
    ((pow_le_pow_left₀ (norm_nonneg _) (fiber_norm_le_on_closure hbound hz) 2).trans hCT)

end HotSpots.Barrel
