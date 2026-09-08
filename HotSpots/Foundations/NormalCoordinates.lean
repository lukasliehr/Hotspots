import HotSpots.Definitions

/-! Explicit orthogonal tangent/normal coordinates and their continuous inverse. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.NormalCoordinates

variable {d : ℕ} (n : Space d)

def tangent : Submodule ℝ (Space d) := (innerSL ℝ n).ker

instance tangent_completeSpace : CompleteSpace (tangent n) :=
  (innerSL ℝ n).isClosed_ker.completeSpace_coe

theorem tangent_inner (y : tangent n) : inner ℝ n (y : Space d) = 0 := y.property

def projection (hn : ‖n‖ = 1) (x : Space d) : tangent n :=
  ⟨x - (inner ℝ n x) • n, by
    change inner ℝ n (x - (inner ℝ n x) • n) = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring⟩

def linearEquiv (hn : ‖n‖ = 1) : (tangent n × ℝ) ≃L[ℝ] Space d where
  toFun p := (p.1 : Space d) + p.2 • n
  invFun x := (projection n hn x, inner ℝ n x)
  left_inv p := by
    have hi : inner ℝ n ((p.1 : Space d) + p.2 • n) = p.2 := by
      rw [inner_add_right, tangent_inner, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    apply Prod.ext
    · apply Subtype.ext
      change (p.1 : Space d) + p.2 • n - inner ℝ n ((p.1 : Space d) + p.2 • n) • n = p.1
      rw [hi, add_sub_cancel_right]
    · exact hi
  right_inv x := by
    change x - (inner ℝ n x) • n + (inner ℝ n x) • n = x
    exact sub_add_cancel _ _
  map_add' p q := by
    change (p.1 : Space d) + q.1 + (p.2 + q.2) • n = _
    rw [add_smul]
    abel
  map_smul' c p := by
    change c • (p.1 : Space d) + (c * p.2) • n = c • ((p.1 : Space d) + p.2 • n)
    rw [smul_add, smul_smul]
  continuous_toFun := ((tangent n).subtypeL.continuous.comp continuous_fst).add
    (continuous_snd.smul continuous_const)
  continuous_invFun :=
    (Continuous.subtype_mk ((continuous_id.sub ((innerSL ℝ n).continuous.smul continuous_const))) _).prodMk
      (innerSL ℝ n).continuous

theorem linearEquiv_apply (hn : ‖n‖ = 1) (p : tangent n × ℝ) :
    linearEquiv n hn p = (p.1 : Space d) + p.2 • n := rfl

def scalarEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun t := c * t
  invFun t := c⁻¹ * t
  left_inv t := by
    change c⁻¹ * (c * t) = t
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv t := by
    change c * (c⁻¹ * t) = t
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  map_add' t s := mul_add _ _ _
  map_smul' a t := by change c * (a * t) = a * (c * t); ring
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem scalarEquiv_inverse (c : ℝ) (hc : c ≠ 0) (t : ℝ) : (scalarEquiv c hc).symm t = c⁻¹ * t := rfl

end HotSpots.NormalCoordinates
