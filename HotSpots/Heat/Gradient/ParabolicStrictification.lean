import HotSpots.Heat.Gradient.QuadraticParabolicBarrier
import HotSpots.Heat.Gradient.StrictParabolicComparison

/-! Subtracting the explicit quadratic barrier gives a strict subsolution. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

def strictify (H : ℝ → Space d → ℝ) (a : Space d) (s C ε t : ℝ) (x : Space d) : ℝ :=
  H t x - ε * barrier a s C t x

theorem strictify_regular {H Ht : ℝ → Space d → ℝ} {s T : ℝ} {K : Set (Space d)}
    (hH : CylinderRegularity H Ht s T K) (a : Space d) (C ε : ℝ) :
    CylinderRegularity (strictify H a s C ε) (fun t x => Ht t x - ε * C) s T K := by
  constructor
  · have hb : Continuous (fun p : ℝ × Space d => ε * barrier a s C p.1 p.2) := by
      unfold barrier radiusSquare
      fun_prop
    exact hH.continuous.sub hb.continuousOn
  · intro t ht x hx
    exact (hH.space t ht x hx).sub
      (contDiffAt_const.mul (((barrier_smooth a s C t).of_le (by decide)).contDiffAt))
  · intro t ht x hx
    exact (hH.time t ht x hx).sub ((barrier_time a x s C t).const_mul ε).hasDerivWithinAt

theorem strictify_gradient {H : ℝ → Space d → ℝ} {a x : Space d} {s C ε t : ℝ}
    (hH : DifferentiableAt ℝ (H t) x) :
    gradient (strictify H a s C ε t) x = gradient (H t) x - (ε * 2) • (x - a) := by
  have hb : DifferentiableAt ℝ (barrier a s C t) x :=
    ((barrier_smooth a s C t).differentiable (by simp)) x
  change (InnerProductSpace.toDual ℝ (Space d)).symm
    (fderiv ℝ (H t - ε • barrier a s C t) x) = _
  rw [fderiv_sub hH (hb.const_smul ε), fderiv_const_smul hb, map_sub, map_smul]
  change gradient (H t) x - ε • gradient (barrier a s C t) x = _
  rw [barrier_gradient, smul_smul]

theorem strictify_laplacian {H : ℝ → Space d → ℝ} {a x : Space d} {s C ε t : ℝ}
    (hH : ContDiffAt ℝ 2 (H t) x) :
    (Δ (strictify H a s C ε t)) x = (Δ (H t)) x - ε * (2 * d) := by
  have hb : ContDiffAt ℝ 2 (barrier a s C t) x :=
    ((barrier_smooth a s C t).of_le (by decide)).contDiffAt
  change (Δ (H t - ε • barrier a s C t)) x = _
  calc
    _ = (Δ (H t)) x - (Δ (ε • barrier a s C t)) x :=
      hH.laplacian_sub (show ContDiffAt ℝ 2 (ε • barrier a s C t) x from hb.const_smul ε)
    _ = _ := by rw [laplacian_smul ε hb, barrier_laplacian]; rfl

theorem strictify_residual {H Ht : ℝ → Space d → ℝ} {b : Space d → Space d}
    {a x : Space d} {s t ε K R : ℝ} (hε : 0 < ε)
    (hH : ContDiffAt ℝ 2 (H t) x) (hb : ‖b x‖ ≤ K) (hx : ‖x - a‖ ≤ R)
    (hpde : Ht t x - (Δ (H t)) x + inner ℝ (b x) (gradient (H t) x) ≤ 0) :
    (Ht t x - ε * (2 * d + 2 * K * R + 1)) -
      (Δ (strictify H a s (2 * d + 2 * K * R + 1) ε t)) x +
      inner ℝ (b x) (gradient (strictify H a s (2 * d + 2 * K * R + 1) ε t) x) ≤ -ε := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hb
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have hi : -(K * R) ≤ inner ℝ (b x) (x - a) :=
    neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans (mul_le_mul hb hx (norm_nonneg _) hK))
  rw [strictify_laplacian hH, strictify_gradient (hH.differentiableAt (by norm_num)),
    inner_sub_right, real_inner_smul_right]
  nlinarith [mul_nonneg hε.le (show 0 ≤ inner ℝ (b x) (x - a) + K * R by linarith)]

theorem strictify_normal {q : Space d → ℝ} {H : ℝ → Space d → ℝ}
    {a x : Space d} {s C ε t r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hH : DifferentiableAt ℝ (H t) x)
    (hn : r ≤ inner ℝ (x - a) (NormalCoordinates.unitNormal (gradient q x)))
    (hb : inner ℝ (gradient (H t) x) (NormalCoordinates.unitNormal (gradient q x)) ≤ 0) :
    inner ℝ (gradient (strictify H a s C ε t) x) (NormalCoordinates.unitNormal (gradient q x)) < 0 := by
  rw [strictify_gradient hH, inner_sub_left, real_inner_smul_left]
  have hi := mul_pos hε (lt_of_lt_of_le hr hn)
  nlinarith

end HotSpots.ClassicalPDE
