import HotSpots.Heat.Approximation.GlobalConvexExtension
import HotSpots.Heat.Approximation.ConvexMollification

/-! Explicit smooth convex Lipschitz approximation, with the exact global additive
error and the uniform relative exponential-weight error. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.ConvexPotential

open LipschitzAnalysis Mollification
variable {d : ℕ} {D : Set (Space d)}

def radiusBump (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : Space d) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

def smooth (E : Space d → ℝ) {ε : ℝ} (hε : 0 < ε) : Space d → ℝ :=
  regularize (ProbabilityKernel.ofBump (radiusBump d hε)) E

theorem smooth_properties {E : Space d → ℝ} {L : ℝ≥0}
    (hE : LipschitzWith L E) (hc : ConvexOn ℝ univ E) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (smooth E hε) ∧ ConvexOn ℝ univ (smooth E hε) ∧
      LipschitzWith L (smooth E hε) ∧ ∀ x, |smooth E hε x - E x| ≤ (L : ℝ) * ε := by
  let k := ProbabilityKernel.ofBump (radiusBump d hε)
  have hk : ContDiff ℝ ∞ k := (radiusBump d hε).contDiff_normed
  have hkc : HasCompactSupport k := (radiusBump d hε).hasCompactSupport_normed
  have hs : tsupport k ⊆ closedBall (0 : Space d) ε := by rw [ProbabilityKernel.ofBump_tsupport]; rfl
  exact ⟨regularize_contDiff hE hk hkc, regularize_convex k hE hc hs,
    regularize_lipschitz k hE hs, fun x => regularize_error k hk.continuous hE hs x⟩

theorem abs_exp_sub_one_le_exp {z a : ℝ} (hz : |z| ≤ a) :
    |Real.exp z - 1| ≤ Real.exp a - 1 := by
  have hu := Real.exp_le_exp.mpr (abs_le.mp hz).2
  have hl := Real.exp_le_exp.mpr (abs_le.mp hz).1
  have hp := Real.add_one_le_exp a
  have hm := Real.add_one_le_exp (-a)
  apply abs_le.mpr
  constructor <;> linarith

theorem relative_exp_error {v u a : ℝ} (h : |v - u| ≤ a) :
    |Real.exp (-v) / Real.exp (-u) - 1| ≤ Real.exp a - 1 := by
  rw [← Real.exp_sub]
  apply abs_exp_sub_one_le_exp
  simpa only [neg_sub_neg, abs_sub_comm] using h

theorem relative_error_tendsto (L : ℝ≥0) :
    Tendsto (fun ε : ℝ => Real.exp ((L : ℝ) * ε) - 1) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun ε : ℝ => Real.exp ((L : ℝ) * ε) - 1) := by fun_prop
  simpa only [mul_zero, Real.exp_zero, sub_self] using hc.tendsto 0

theorem exists_smooth_convex_approximation (hb : Bornology.IsBounded D) (hn : D.Nonempty)
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hU : ConvexOn ℝ D U) :
    ∃ E : Space d → ℝ, LipschitzWith L E ∧ ConvexOn ℝ univ E ∧ EqOn E U D ∧
      ∀ ε : ℝ, ∀ hε : 0 < ε,
        ContDiff ℝ ∞ (smooth E hε) ∧ ConvexOn ℝ univ (smooth E hε) ∧
        LipschitzWith L (smooth E hε) ∧
        (∀ x, |smooth E hε x - E x| ≤ (L : ℝ) * ε) ∧
        (∀ x ∈ D, |Real.exp (-smooth E hε x) / Real.exp (-U x) - 1| ≤ Real.exp ((L : ℝ) * ε) - 1) := by
  obtain ⟨E, hE, hc, hEq⟩ := exists_global_extension hb hn hL hU
  refine ⟨E, hE, hc, hEq, fun ε hε => ?_⟩
  have hs := smooth_properties hE hc hε
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, fun x hx => ?_⟩
  apply relative_exp_error
  rw [← hEq hx]
  exact hs.2.2.2 x

end HotSpots.ConvexPotential
