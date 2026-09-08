import HotSpots.Foundations.BarrelFormProjection
import HotSpots.Foundations.SpherePoincare

/-! The spherical slice has exactly radius times the fiber gradient. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Barrel

def slicePoint {k p : ℕ} (x : Space k) (r : ℝ) (v : Space p) : Space (k + p) :=
  baseInclusion k p x + r • fiberInclusion k p v

theorem slicePoint_coordinates {k p : ℕ} (x : Space k) (r : ℝ) (v : Space p) :
    coordinates k p (slicePoint x r v) = (x, r • v) := by
  simp only [slicePoint, map_add, map_smul, baseInclusion_coordinates, fiberInclusion_coordinates]
  simp

theorem slicePoint_assembly {k p : ℕ} (x : Space k) (r : Polar.PositiveRadius) (θ : Polar.UnitSphere p) :
    slicePoint x r.1 (θ : Space p) = angularAssembly k p ((x, r), θ) := by
  apply (coordinates k p).injective
  rw [slicePoint_coordinates, angularAssembly_coordinates]

def fiberSlice {k p : ℕ} (f : Space (k + p) → ℝ) (x : Space k) (r : ℝ) : Space p → ℝ :=
  fun v => f (slicePoint x r v)

theorem fiberSlice_contDiff {k p : ℕ} {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Space k) (r : ℝ) : ContDiff ℝ 1 (fiberSlice f x r) := by
  unfold fiberSlice slicePoint
  fun_prop

theorem fiberSlice_gradient {k p : ℕ} {f : Space (k + p) → ℝ} (hf : Differentiable ℝ f)
    (x : Space k) (r : ℝ) (v : Space p) :
    gradient (fiberSlice f x r) v = r • fiberMap k p (gradient f (slicePoint x r v)) := by
  have hp := (hasFDerivAt_const (baseInclusion k p x) v).add
    ((fiberInclusion k p).hasFDerivAt.const_smul r)
  have hd := (hf (slicePoint x r v)).hasFDerivAt.comp v hp
  change HasFDerivAt (fiberSlice f x r) _ v at hd
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, zero_add, smul_apply, map_smul, smul_eq_mul, real_inner_smul_left]
  rw [← inner_gradient_left]
  have he : inner ℝ (gradient f (slicePoint x r v)) (fiberInclusion k p z) =
      inner ℝ (fiberMap k p (gradient f (slicePoint x r v))) z := by
    rw [real_inner_comm, fiberInclusion_inner, real_inner_comm]
  rw [he]

theorem tangentProjection_radial_sub {p : ℕ} (θ : Polar.UnitSphere p) (v : Space p) (b : ℝ) :
    SphereAnalysis.tangentProjection θ (v - b • (θ : Space p)) = SphereAnalysis.tangentProjection θ v := by
  have hz : SphereAnalysis.tangentProjection θ (θ : Space p) = 0 := by
    rw [SphereAnalysis.tangentProjection_apply, SphereAnalysis.sphere_inner_self, one_smul, sub_self]
  rw [map_sub, map_smul, hz, smul_zero, sub_zero]

theorem tangentProjection_norm_le {p : ℕ} (θ : Polar.UnitSphere p) (v : Space p) :
    ‖SphereAnalysis.tangentProjection θ v‖ ≤ ‖v‖ := by
  have h := SphereAnalysis.norm_radial_add_tangent θ (inner ℝ (θ : Space p) v) v
  have he : inner ℝ (θ : Space p) v • (θ : Space p) + SphereAnalysis.tangentProjection θ v = v := by
    rw [SphereAnalysis.tangentProjection_apply]
    abel
  rw [he] at h
  nlinarith [sq_nonneg (inner ℝ (θ : Space p) v), norm_nonneg v,
    norm_nonneg (SphereAnalysis.tangentProjection θ v)]

theorem fiberSlice_tangential_bound {k p : ℕ} {f : Space (k + p) → ℝ}
    (hf : Differentiable ℝ f) (x : Space k) (r : ℝ) (θ : Polar.UnitSphere p)
    (a : Space k) (b : ℝ) :
    ‖SphereAnalysis.tangentialGradient (fiberSlice f x r) θ‖ ^ 2 ≤
      r ^ 2 * ‖gradient f (slicePoint x r (θ : Space p)) -
        (coordinates k p).symm (a, b • (θ : Space p))‖ ^ 2 := by
  rw [SphereAnalysis.tangentialGradient, fiberSlice_gradient hf, map_smul,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  let v := gradient f (slicePoint x r (θ : Space p))
  have he : fiberMap k p (v - (coordinates k p).symm (a, b • (θ : Space p))) =
      fiberMap k p v - b • (θ : Space p) := by
    simp only [map_sub, fiberMap_apply, (coordinates k p).apply_symm_apply]
  have ht := (tangentProjection_norm_le θ (fiberMap k p v - b • (θ : Space p))).trans
    (he ▸ fiberMap_norm_le k p (v - (coordinates k p).symm (a, b • (θ : Space p))))
  rw [tangentProjection_radial_sub] at ht
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

end HotSpots.Barrel
