import HotSpots.Heat.Gradient.SpatialExtremum

/-! Exact derivatives of the quadratic strict barrier. -/

noncomputable section
set_option autoImplicit false
open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

def radiusSquare (a x : Space d) : ℝ := ‖x - a‖ ^ 2

theorem radiusSquare_smooth (a : Space d) : ContDiff ℝ ∞ (radiusSquare a) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

theorem radiusSquare_fderiv (a x : Space d) :
    fderiv ℝ (radiusSquare a) x = (2 : ℝ) • innerSL ℝ (x - a) := by
  have h := ((hasFDerivAt_id x).sub_const a).norm_sq
  change fderiv ℝ (fun y => ‖y - a‖ ^ 2) x = _
  simpa only [id_eq, ContinuousLinearMap.comp_id, two_smul] using h.fderiv

theorem radiusSquare_gradient (a x : Space d) : gradient (radiusSquare a) x = (2 : ℝ) • (x - a) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, radiusSquare_fderiv, real_inner_smul_left]
  rfl

theorem radiusSquare_hessian (a x v w : Space d) :
    (fderiv ℝ (fderiv ℝ (radiusSquare a)) x) v w = 2 * inner ℝ v w := by
  have he : fderiv ℝ (radiusSquare a) = fun y => (2 : ℝ) • innerSL ℝ (y - a) :=
    funext (radiusSquare_fderiv a)
  rw [he]
  have h := ((innerSL ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)).const_smul (2 : ℝ)
  change HasFDerivAt (fun y => (2 : ℝ) • innerSL ℝ (y - a))
    ((2 : ℝ) • (innerSL ℝ).comp (ContinuousLinearMap.id ℝ (Space d))) x at h
  rw [h.fderiv]
  rfl

theorem radiusSquare_laplacian (a x : Space d) : (Δ (radiusSquare a)) x = 2 * (d : ℝ) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    radiusSquare_hessian]
  simp [mul_comm]

def barrier (a : Space d) (s C t : ℝ) (x : Space d) : ℝ := radiusSquare a x + C * (t - s)

theorem barrier_smooth (a : Space d) (s C t : ℝ) : ContDiff ℝ ∞ (barrier a s C t) :=
  (radiusSquare_smooth a).add contDiff_const

theorem barrier_time (a x : Space d) (s C t : ℝ) :
    HasDerivAt (fun τ => barrier a s C τ x) C t := by
  have h := (((hasDerivAt_id t).sub_const s).const_mul C).const_add (radiusSquare a x)
  change HasDerivAt (fun τ => barrier a s C τ x) (C * 1) t at h
  simpa only [mul_one] using h

theorem barrier_gradient (a x : Space d) (s C t : ℝ) :
    gradient (barrier a s C t) x = (2 : ℝ) • (x - a) := by
  change gradient (fun y => radiusSquare a y + C * (t - s)) x = _
  have he : gradient (fun y => radiusSquare a y + C * (t - s)) x = gradient (radiusSquare a) x := by
    simp only [gradient, fderiv_add_const]
  rw [he, radiusSquare_gradient]

theorem barrier_laplacian (a x : Space d) (s C t : ℝ) :
    (Δ (barrier a s C t)) x = 2 * (d : ℝ) := by
  change (Δ (radiusSquare a + (fun _ : Space d => C * (t - s)))) x = _
  have hf : ContDiffAt ℝ 2 (radiusSquare a) x := (radiusSquare_smooth a).contDiffAt.of_le (by decide)
  rw [hf.laplacian_add contDiffAt_const]
  simp [radiusSquare_laplacian]

end HotSpots.ClassicalPDE
