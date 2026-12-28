import HotSpots.Heat.Gradient.SpaceTimeDifferential
import HotSpots.Heat.Gradient.FiniteDiffusionCalculus
import HotSpots.Heat.Gradient.ConvexHessianSign

/-! Identifying coordinate diffusion and the drift Hessian contraction with
the actual spatial Laplacian, gradient, and convex Hessian. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

def potentialDrift (U : Space d → ℝ) (i : Fin d) : ℝ × Space d → ℝ :=
  directional (spaceBasis i) (spaceLift U)

theorem spaceLift_second {U : Space d → ℝ} {x : Space d} (hU : ContDiffAt ℝ 2 U x)
    (t : ℝ) (u v : Space d) :
    directional (spatialDirection u) (directional (spatialDirection v) (spaceLift U)) (t, x) =
      (fderiv ℝ (fderiv ℝ U) x) u v := by
  have h := spatialSlice_second (spaceLift_contDiffAt (t := t) hU) u v
  change directional u (directional v U) x = _ at h
  rw [directional_second hU] at h
  exact h.symm

theorem potentialDrift_contDiffAt {U : Space d → ℝ} {x : Space d} {m n : ℕ∞ω}
    (hU : ContDiffAt ℝ n U x) (hmn : m + 1 ≤ n) (t : ℝ) (i : Fin d) :
    ContDiffAt ℝ m (potentialDrift U i) (t, x) :=
  directional_contDiffAt (spaceLift_contDiffAt hU) hmn (spaceBasis i)

theorem spatial_diffusion {U : Space d → ℝ} {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hU : DifferentiableAt ℝ U x) (hF : ContDiffAt ℝ 2 F (t, x)) :
    diffusion spaceBasis (potentialDrift U) F (t, x) = (Δ (spatialSlice F t)) x -
      inner ℝ (gradient U x) (gradient (spatialSlice F t) x) := by
  rw [diffusion, ← spatialSlice_laplacian hF]
  congr 1
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner (gradient U x) (gradient (spatialSlice F t) x)]
  apply Finset.sum_congr rfl
  intro i _
  change directional (spatialDirection (EuclideanSpace.basisFun (Fin d) ℝ i)) (spaceLift U) (t, x) *
    directional (spaceBasis i) F (t, x) = _
  rw [spaceLift_directional hU, ← spatialSlice_gradient_component (hF.differentiableAt (by norm_num))]
  simp only [directional, inner_gradient_left, inner_gradient_right, conj_trivial]

theorem spatial_hessian_contraction {U : Space d → ℝ} {F : ℝ × Space d → ℝ} {t : ℝ} {x : Space d}
    (hU : ContDiffAt ℝ 2 U x) (hF : DifferentiableAt ℝ F (t, x)) :
    (∑ i, ∑ k, directional (spaceBasis i) (potentialDrift U k) (t, x) *
      directional (spaceBasis i) F (t, x) * directional (spaceBasis k) F (t, x)) =
    (fderiv ℝ (fderiv ℝ U) x) (gradient (spatialSlice F t) x) (gradient (spatialSlice F t) x) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let g := gradient (spatialSlice F t) x
  have hg : g = ∑ i, directional (spaceBasis i) F (t, x) • e i := by
    have h := e.sum_repr g
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [e.repr_apply_apply, real_inner_comm]
    exact spatialSlice_gradient_component hF i
  have hh : (fderiv ℝ (fderiv ℝ U) x) g g =
      ∑ i, ∑ k, (fderiv ℝ (fderiv ℝ U) x) (e i) (e k) *
        directional (spaceBasis i) F (t, x) * directional (spaceBasis k) F (t, x) := by
    calc
      _ = (fderiv ℝ (fderiv ℝ U) x)
          (∑ i, directional (spaceBasis i) F (t, x) • e i)
          (∑ i, directional (spaceBasis i) F (t, x) • e i) := by rw [← hg]
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [hU.isSymmSndFDerivAt (by norm_num) (e k) (e i)]
        ring
  rw [hh]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  exact spaceLift_second hU t (e i) (e k)

end HotSpots.ClassicalPDE
