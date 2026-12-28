import HotSpots.Heat.Approximation.NormalCoordinates
import HotSpots.Sobolev.WeakGradient.SmoothGradient
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! A regular smooth level has a smooth graph over its tangent hyperplane.
The normal derivative is the positive gradient norm, with reciprocal inverse. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.NormalCoordinates

variable {d : ℕ}

def unitNormal (g : Space d) : Space d := ‖g‖⁻¹ • g

theorem unitNormal_norm {g : Space d} (hg : g ≠ 0) : ‖unitNormal g‖ = 1 := by
  rw [unitNormal, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

theorem inner_unitNormal {g : Space d} (hg : g ≠ 0) : inner ℝ g (unitNormal g) = ‖g‖ := by
  rw [unitNormal, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
    ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]

def joint (q : Space d → ℝ) (x n : Space d) (hn : ‖n‖ = 1) (p : tangent n × ℝ) : ℝ :=
  q (x + linearEquiv n hn p)

theorem joint_smooth {q : Space d → ℝ} (hq : ContDiff ℝ ∞ q) (x n : Space d) (hn : ‖n‖ = 1) :
    ContDiff ℝ ∞ (joint q x n hn) :=
  hq.comp (contDiff_const.add (linearEquiv n hn).contDiff)

theorem normal_partial {q : Space d → ℝ} (hq : ContDiff ℝ ∞ q) (x : Space d)
    (hg : gradient q x ≠ 0) :
    (fderiv ℝ (joint q x (unitNormal (gradient q x)) (unitNormal_norm hg)) 0).comp
      (ContinuousLinearMap.inr ℝ (tangent (unitNormal (gradient q x))) ℝ) =
        (scalarEquiv ‖gradient q x‖ (norm_ne_zero_iff.mpr hg)).toContinuousLinearMap := by
  let n := unitNormal (gradient q x)
  let hn := unitNormal_norm hg
  let L := linearEquiv n hn
  have ha : HasFDerivAt (fun p : tangent n × ℝ => x + L p) L.toContinuousLinearMap 0 := by
    exact L.hasFDerivAt.const_add x
  have hf : HasFDerivAt q (fderiv ℝ q x) (x + L 0) := by
    simpa only [map_zero, add_zero] using ((hq.differentiable (by simp)) x).hasFDerivAt
  have hj := hf.comp 0 ha
  change HasFDerivAt (joint q x n hn) ((fderiv ℝ q x).comp L.toContinuousLinearMap) 0 at hj
  rw [hj.fderiv]
  apply ContinuousLinearMap.ext
  intro t
  change (fderiv ℝ q x) ((0 : Space d) + t • n) = ‖gradient q x‖ * t
  rw [zero_add, map_smul, ← inner_gradient_left]
  change t * inner ℝ (gradient q x) (unitNormal (gradient q x)) = ‖gradient q x‖ * t
  rw [inner_unitNormal hg, mul_comm]

theorem regular_level_graph {q : Space d → ℝ} (hq : ContDiff ℝ ∞ q) (x : Space d)
    (hg : gradient q x ≠ 0) :
    ∃ ψ : tangent (unitNormal (gradient q x)) → ℝ,
      ψ 0 = 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧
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
    hc.contDiffAt_implicitFunction (by simp) hi, ?_, ?_⟩
  · have ht := hc.eventually_apply_eq_iff_implicitFunction (by simp) hi
    simpa only [F, joint, map_zero, add_zero] using ht
  · have ht := hc.eventually_apply_implicitFunction (by simp) hi
    change ∀ᶠ y : tangent n in 𝓝 0, F (y, ψ y) = F 0 at ht
    change ∀ᶠ y : tangent n in 𝓝 0, q (x + (y : Space d) + ψ y • n) = q x
    simpa only [F, joint, map_zero, add_zero, linearEquiv_apply, add_assoc] using ht

end HotSpots.NormalCoordinates
