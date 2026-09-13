import HotSpots.Foundations.RadialProjectionHessian

/-! Exact polar Laplacian formula for an arbitrary ambient C2 spherical pullback. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric Laplacian
open scoped Topology ContDiff BigOperators
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

theorem laplacian_eq_coordinateTrace {F : Space n → ℝ} {z : Space n} (hF : ContDiffAt ℝ 2 F z) :
    (Δ F) z = coordinateTrace (fderiv ℝ (gradient F) z) := by
  rw [Barrel.laplacian_eq_sum_gradient_differential hF]
  simp [coordinateTrace, EuclideanSpace.inner_single_right]

theorem pullback_laplacian {F : Space n → ℝ} (hF : ContDiff ℝ 2 F)
    (R : ℝ) {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere n) :
    (Δ (pullback R F)) (r • (u : Space n)) =
      (R / r) ^ 2 * ((Δ F) (R • (u : Space n)) -
        inner ℝ (u : Space n) (fderiv ℝ (gradient F) (R • (u : Space n)) u)) -
      R / r ^ 2 * ((n : ℝ) - 1) * inner ℝ (u : Space n) (gradient F (R • (u : Space n))) := by
  rw [laplacian_eq_coordinateTrace (pullback_contDiffAt hF R (pos_smul_ne_zero hr u)),
    pullback_hessian hF R hr u, coordinateTrace_hessianMap,
    ← laplacian_eq_coordinateTrace hF.contDiffAt]

theorem pullback_residual_formula {F : Space n → ℝ} (hF : ContDiff ℝ 2 F)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hRn : R ^ 2 = 4 * (n : ℝ))
    (u : Polar.UnitSphere n) :
    ((Δ F) (R • (u : Space n)) -
        inner ℝ (R • (u : Space n)) (gradient F (R • (u : Space n))) / 4) -
      (Δ (pullback R F)) (r • (u : Space n)) =
      (1 - (R / r) ^ 2) * ((Δ F) (R • (u : Space n)) -
        R / 4 * inner ℝ (u : Space n) (gradient F (R • (u : Space n)))) +
      (R / r) ^ 2 * inner ℝ (u : Space n) (fderiv ℝ (gradient F) (R • (u : Space n)) u) -
      R / r ^ 2 * inner ℝ (u : Space n) (gradient F (R • (u : Space n))) := by
  rw [pullback_laplacian hF R hr u, real_inner_smul_left]
  have hn' : (n : ℝ) = R ^ 2 / 4 := by linarith
  rw [hn']
  field_simp
  <;> ring

end HotSpots.RadialProjection
