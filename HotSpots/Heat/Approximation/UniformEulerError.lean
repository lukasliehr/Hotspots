import HotSpots.Heat.Approximation.EulerScalarBounds

/-! A scalar supremum error independent of time, domain, weight and spectrum. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology NNReal

namespace HotSpots.Spectral

def eulerErrorSet (n : ℕ) : Set ℝ :=
  (fun x : ℝ => |scalarEuler n x - Real.exp (-x)|) '' Ici 0

def eulerError (n : ℕ) : ℝ := sSup (eulerErrorSet n)

theorem eulerErrorSet_zero (n : ℕ) : 0 ∈ eulerErrorSet n := by
  exact ⟨0, by simp, by simp [scalarEuler]⟩

theorem eulerErrorSet_nonempty (n : ℕ) : (eulerErrorSet n).Nonempty :=
  ⟨0, eulerErrorSet_zero n⟩

theorem eulerErrorSet_bddAbove (n : ℕ) : BddAbove (eulerErrorSet n) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact scalarEuler_error_le_one n hx

theorem eulerError_nonneg (n : ℕ) : 0 ≤ eulerError n :=
  le_csSup (eulerErrorSet_bddAbove n) (eulerErrorSet_zero n)

theorem eulerError_le_one (n : ℕ) : eulerError n ≤ 1 := by
  apply csSup_le (eulerErrorSet_nonempty n)
  rintro _ ⟨x, hx, rfl⟩
  exact scalarEuler_error_le_one n hx

theorem scalarEuler_error_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |scalarEuler n x - Real.exp (-x)| ≤ eulerError n :=
  le_csSup (eulerErrorSet_bddAbove n) ⟨x, hx, rfl⟩

theorem eulerError_le_of_uniform {n : ℕ} {C : ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → |scalarEuler n x - Real.exp (-x)| ≤ C) :
    eulerError n ≤ C := by
  apply csSup_le (eulerErrorSet_nonempty n)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem euler_compact_bound_tendsto (R : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (R ^ 2 / (2 * (n + 1))) - 1) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R ^ 2 / 2)
  have he : Tendsto (fun n : ℕ => R ^ 2 / (2 * (n + 1))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => R ^ 2 / 2 * (1 / (n + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using h
    apply h0.congr
    intro n
    field_simp
  simpa using ((Real.continuous_exp.tendsto 0).comp he).sub_const 1

theorem eulerError_tendsto : Tendsto eulerError atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have ht : Tendsto (fun R : ℝ => 2 * Real.exp (-R)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2
  obtain ⟨R, hRsmall, hR⟩ := ((ht.eventually
    (eventually_lt_nhds (show (0 : ℝ) < ε / 4 by positivity))).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hc := (euler_compact_bound_tendsto R).eventually
    (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by positivity))
  have htail : Tendsto (fun n => scalarEuler n R + Real.exp (-R)) atTop
      (𝓝 (2 * Real.exp (-R))) := by
    simpa only [two_mul] using (scalarEuler_tendsto R).add_const (Real.exp (-R))
  have hd := htail.eventually (eventually_lt_nhds (show 2 * Real.exp (-R) < ε / 2 by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.and hd)
  refine ⟨N, fun n hn => ?_⟩
  have hb : eulerError n ≤ ε / 2 := by
    apply eulerError_le_of_uniform
    intro x hx
    by_cases hxR : x ≤ R
    · exact (scalarEuler_compact_bound n hx hxR).trans (hN n hn).1.le
    · exact (scalarEuler_tail_bound n hR.le (le_of_not_ge hxR)).trans (hN n hn).2.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (eulerError_nonneg n)]
  linarith

/-- The literal N-step supremum, with the harmless N=0 index filled by N=1. -/
theorem eulerError_step_count {N : ℕ} (hN : 1 ≤ N) :
    eulerError (N - 1) = sSup ((fun x : ℝ =>
      |((1 + x / N)⁻¹) ^ N - Real.exp (-x)|) '' Ici 0) := by
  have hn : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hc : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hn
  simp only [eulerError, eulerErrorSet, scalarEuler, hc, hn]

theorem eulerError_step_count_tendsto :
    Tendsto (fun N : ℕ => eulerError (N - 1)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.add_sub_cancel] using eulerError_tendsto

theorem eulerFactor_error_le {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ≥0) (n : ℕ) :
    |eulerFactor μ t n - heatFactor μ t| ≤ eulerError n := by
  have h := scalarEuler_error_le n (mul_nonneg t.coe_nonneg hμ)
  convert h using 1
  congr 2
  · unfold eulerFactor scalarEuler
    congr 3
    ring
  · unfold heatFactor
    congr 1
    ring

end HotSpots.Spectral
