import HotSpots.Heat.Approximation.RegularLevelGraph
import HotSpots.Regularity.Elliptic.SmoothLocalInverse

/-! The regular level graph is smooth on one actual open neighborhood. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.NormalCoordinates
variable {d : ℕ}

theorem regular_level_graph_neighborhood {q : Space d → ℝ} (hq : ContDiff ℝ ∞ q) (x : Space d)
    (hg : gradient q x ≠ 0) :
    ∃ ψ : tangent (unitNormal (gradient q x)) → ℝ,
      ψ 0 = 0 ∧ (∃ O, IsOpen O ∧ (0 : tangent (unitNormal (gradient q x))) ∈ O ∧ ContDiffOn ℝ ∞ ψ O) ∧
      (∀ᶠ p : tangent (unitNormal (gradient q x)) × ℝ in 𝓝 0,
        q (x + linearEquiv (unitNormal (gradient q x)) (unitNormal_norm hg) p) = q x ↔ ψ p.1 = p.2) ∧
      (∀ᶠ y : tangent (unitNormal (gradient q x)) in 𝓝 0,
        q (x + (y : Space d) + ψ y • unitNormal (gradient q x)) = q x) := by
  let n := unitNormal (gradient q x)
  let hn := unitNormal_norm hg
  let F := joint q x n hn
  have hc : ContDiffAt ℝ ∞ F 0 := (joint_smooth hq x n hn).contDiffAt
  have hi : ((fderiv ℝ F 0).comp (ContinuousLinearMap.inr ℝ (tangent n) ℝ)).IsInvertible := by
    rw [normal_partial hq x hg]
    exact ContinuousLinearMap.isInvertible_equiv
  let ψ := hc.implicitFunction (by simp) hi
  refine ⟨ψ, hc.implicitFunction_apply_self (by simp) hi,
    (joint_smooth hq x n hn).exists_implicit_smooth_neighborhood hi, ?_, ?_⟩
  · have ht := hc.eventually_apply_eq_iff_implicitFunction (by simp) hi
    simpa only [F, joint, map_zero, add_zero] using ht
  · have ht := hc.eventually_apply_implicitFunction (by simp) hi
    change ∀ᶠ y : tangent n in 𝓝 0, F (y, ψ y) = F 0 at ht
    change ∀ᶠ y : tangent n in 𝓝 0, q (x + (y : Space d) + ψ y • n) = q x
    simpa only [F, joint, map_zero, add_zero, linearEquiv_apply, add_assoc] using ht

end HotSpots.NormalCoordinates
