import HotSpots.Barrel.OuterTrace.BarrelRadialFunction

/-! The smooth radial Green identity on each literal unaveraged barrel ray. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped ENNReal NNReal Topology ContDiff

namespace HotSpots.Barrel
open WeightedSobolev SphereAnalysis

theorem fiber_rayAssembly {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}
    {y : Space k × Polar.UnitSphere p} (hy : y.1 ∈ D) (s : ℝ) :
    fiberMap k p (rayAssembly D R (s, y)) = (R y.1 * s) • (y.2 : Space p) := by
  rw [rayAssembly_apply hy, fiberMap_apply, (coordinates k p).apply_symm_apply]

theorem smooth_barrel_ray_green {k p : ℕ} (hp : 0 < p)
    {D : Set (Space k)} {R : Space k → ℝ} (hpos : ∀ x ∈ D, 0 < R x)
    {b : Space p → ℝ} {B : ℝ → ℝ}
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B) (hB0 : deriv B 0 = 0)
    (he : ∀ w, b w = B ‖w‖)
    {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f)
    {y : Space k × Polar.UnitSphere p} (hy : y.1 ∈ D) :
    (∫ s, inner ℝ (gradient b (fiberMap k p (rayAssembly D R (s, y))))
        (fiberMap k p (gradient f (rayAssembly D R (s, y)))) ∂beta p) =
      ((p : ℝ) * deriv B (R y.1) / R y.1) * f (rayAssembly D R (1, y)) -
        ∫ s, (Δ b) (fiberMap k p (rayAssembly D R (s, y))) *
          f (rayAssembly D R (s, y)) ∂beta p := by
  let H : ℝ → ℝ := fun s => f (rayAssembly D R (s, y))
  have hsmooth : ContDiff ℝ 1 H := hf.comp (rayAssembly_contDiff (D := D) (R := R) y 1)
  have h := smooth_radial_green hp (hpos y.1 hy) hB hB0 hsmooth
  have hl : (∫ s, inner ℝ (gradient b (fiberMap k p (rayAssembly D R (s, y))))
        (fiberMap k p (gradient f (rayAssembly D R (s, y)))) ∂beta p) =
      ∫ s, (deriv B (R y.1 * s) / R y.1) * deriv H s ∂beta p := by
    apply integral_congr_ae
    filter_upwards [beta_ae_unit hp] with s hs
    rw [fiber_rayAssembly hy, radial_gradient_pos_smul (hB.differentiable (by norm_num))
      he (mul_pos (hpos y.1 hy) hs.1) y.2, real_inner_smul_left]
    have hd : deriv H s = rayDerivative D R (gradient f) (s, y) :=
      (smoothRay_hasDerivAt (D := D) (R := R) hf y s).deriv
    rw [hd]
    simp only [rayDerivative, interiorRadius_eq hy]
    rw [real_inner_comm (y.2 : Space p)]
    field_simp [(hpos y.1 hy).ne']
  have hr : (∫ s, radialLaplacianValue p B (R y.1 * s) * H s ∂beta p) =
      ∫ s, (Δ b) (fiberMap k p (rayAssembly D R (s, y))) *
        f (rayAssembly D R (s, y)) ∂beta p := by
    apply integral_congr_ae
    filter_upwards [beta_ae_unit hp] with s hs
    rw [fiber_rayAssembly hy, radial_laplacian_pos_smul hb hB he
      (mul_pos (hpos y.1 hy) hs.1) y.2]
  rw [hl, h, hr]

end HotSpots.Barrel
