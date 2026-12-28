import HotSpots.Barrel.OuterTrace.BarrelRayL2
import HotSpots.Core.SpectralGap.IntervalACWeakPair

/-! The actual chain rule on each unaveraged radial ray and its full
one-dimensional compact-test weak formulation for smooth functions. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Barrel

variable {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}

theorem rayAssembly_hasDerivAt (y : Space k × Polar.UnitSphere p) (s : ℝ) :
    HasDerivAt (fun t => rayAssembly D R (t, y)) (rayVelocity D R (s, y)) s := by
  let r := interiorRadius D R y.1
  have hp := (hasDerivAt_const s y.1).prodMk
    (((hasDerivAt_id s).const_mul r).smul_const (y.2 : Space p))
  have hd := (coordinates k p).symm.hasFDerivAt.comp_hasDerivAt s hp
  change HasDerivAt
    (fun t => (coordinates k p).symm (y.1, (r * t) • (y.2 : Space p)))
    ((coordinates k p).symm (0, r • (y.2 : Space p))) s
  simpa only [Function.comp_def, id_eq, mul_one] using! hd

theorem rayAssembly_contDiff (y : Space k × Polar.UnitSphere p) (m : ℕ∞ω) :
    ContDiff ℝ m (fun s => rayAssembly D R (s, y)) := by
  change ContDiff ℝ m ((coordinates k p).symm ∘
    (fun s : ℝ => (y.1, (interiorRadius D R y.1 * s) • (y.2 : Space p))))
  exact (coordinates k p).symm.contDiff.comp
    (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).smul contDiff_const))

def rayDerivative {k p : ℕ} (D : Set (Space k)) (R : Space k → ℝ)
    (G : Space (k + p) → Space (k + p))
    (z : ℝ × (Space k × Polar.UnitSphere p)) : ℝ :=
  interiorRadius D R z.2.1 *
    inner ℝ (fiberMap k p (G (rayAssembly D R z))) (z.2.2 : Space p)

theorem rayDerivative_apply {x : Space k} (hx : x ∈ D)
    (G : Space (k + p) → Space (k + p)) (s : ℝ) (θ : Polar.UnitSphere p) :
    rayDerivative D R G (s, (x, θ)) =
      R x * inner ℝ
        (fiberMap k p (G ((coordinates k p).symm (x, (R x * s) • (θ : Space p)))))
        (θ : Space p) := by
  simp only [rayDerivative, rayAssembly_apply hx, interiorRadius_eq hx]

theorem smoothRay_hasDerivAt {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f)
    (y : Space k × Polar.UnitSphere p) (s : ℝ) :
    HasDerivAt (fun t => f (rayAssembly D R (t, y)))
      (rayDerivative D R (gradient f) (s, y)) s := by
  have hd := ((hf.differentiable one_ne_zero) (rayAssembly D R (s, y))).hasFDerivAt.comp_hasDerivAt s
    (rayAssembly_hasDerivAt (D := D) (R := R) y s)
  have he : fderiv ℝ f (rayAssembly D R (s, y)) (rayVelocity D R (s, y)) =
      rayDerivative D R (gradient f) (s, y) := by
    rw [← inner_gradient_left, real_inner_comm, rayVelocity_inner]
    rfl
  simpa only [Function.comp_def, he] using! hd

theorem smoothRay_weak_pair {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f)
    (y : Space k × Polar.UnitSphere p) {a b : ℝ} (hab : a ≤ b) :
    RealLine.HasWeakDerivative (Ioo a b) (fun s => f (rayAssembly D R (s, y)))
      (fun s => rayDerivative D R (gradient f) (s, y)) := by
  have hs : ContDiff ℝ 1 (fun s => f (rayAssembly D R (s, y))) :=
    hf.comp (rayAssembly_contDiff y 1)
  have hg : Continuous (fun s => rayDerivative D R (gradient f) (s, y)) := by
    change Continuous (fun s : ℝ => interiorRadius D R y.1 *
      inner ℝ (fiberMap k p (gradient f (rayAssembly D R (s, y)))) (y.2 : Space p))
    have hbase : Continuous (fun s : ℝ =>
        fiberMap k p (gradient f (rayAssembly D R (s, y)))) :=
      (fiberMap k p).continuous.comp
        ((continuous_gradient hf).comp (rayAssembly_contDiff (D := D) (R := R) y 1).continuous)
    exact (continuous_const : Continuous (fun _ : ℝ => interiorRadius D R y.1)).mul
      (hbase.inner (𝕜 := ℝ) (continuous_const : Continuous (fun _ : ℝ => (y.2 : Space p))))
  exact RealLine.weakDerivative_of_ac_interval hab hs.contDiffOn.absolutelyContinuousOnInterval
    (RealLine.continuous_memLp_interval hs.continuous.continuousOn)
    (RealLine.continuous_memLp_interval hg.continuousOn)
    (Eventually.of_forall fun s => (smoothRay_hasDerivAt hf y s).deriv)

end HotSpots.Barrel
