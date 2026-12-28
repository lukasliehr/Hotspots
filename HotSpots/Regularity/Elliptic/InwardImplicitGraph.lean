import HotSpots.Regularity.Elliptic.InwardNormalFrame
import HotSpots.Regularity.Elliptic.ImplicitGraphSide

/-! A smooth implicit graph in actual orthogonal Euclidean coordinates,
with the regular sublevel on the positive side of the last coordinate. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.NormalCoordinates
variable {n : ℕ}

theorem inward_implicit_graph {q : Space (n + 1) → ℝ} (hq : ContDiff ℝ ∞ q)
    (x : Space (n + 1)) (hg : gradient q x ≠ 0) :
    ∃ γ : Space n → ℝ, γ 0 = 0 ∧
      (∃ O, IsOpen O ∧ (0 : Space n) ∈ O ∧ ContDiffOn ℝ ∞ γ O) ∧
      ∀ᶠ p : Space n × ℝ in 𝓝 0,
        q (inwardFrame (gradient q x) (swapPoint n p) + x) < q x ↔ γ p.1 < p.2 := by
  let F := inwardJoint q x
  have hF : ContDiff ℝ ∞ F := inwardJoint_smooth hq x
  have hi : ((fderiv ℝ F 0).comp (ContinuousLinearMap.inr ℝ (Space n) ℝ)).IsInvertible := by
    rw [inwardJoint_normal hq x hg]
    exact ContinuousLinearMap.isInvertible_equiv
  let γ := hF.contDiffAt.implicitFunction (by simp) hi
  have hγ0 : γ 0 = 0 := hF.contDiffAt.implicitFunction_apply_self (by simp) hi
  have hn : (fderiv ℝ F 0) (0, 1) < 0 := by
    have he := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) (inwardJoint_normal hq x hg)
    change (fderiv ℝ F 0) (0, 1) = -‖gradient q x‖ * 1 at he
    rw [he, mul_one]
    exact neg_neg_of_pos (norm_pos_iff.mpr hg)
  have hγ : ContinuousAt γ 0 := (hF.contDiffAt.contDiffAt_implicitFunction (by simp) hi).continuousAt
  have hlevel : ∀ᶠ y in 𝓝 (0 : Space n), F (y, γ y) = F 0 :=
    hF.contDiffAt.eventually_apply_implicitFunction (by simp) hi
  refine ⟨γ, hγ0, hF.exists_implicit_smooth_neighborhood hi, ?_⟩
  have hs := implicit_graph_side hF hn hγ hγ0 hlevel
  simpa only [F, inwardJoint, map_zero, zero_add] using hs

end HotSpots.NormalCoordinates
