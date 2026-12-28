import HotSpots.Barrel.Angular.BarrelAngularLipschitz
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The exact differential of spherical sampling away from the fiber axis. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Barrel

def radialDirection {p : ℕ} (w : Space p) : Space p := ‖w‖⁻¹ • w

def radiusDerivative {k p : ℕ} (z : Space (k + p)) : Space (k + p) →L[ℝ] ℝ :=
  (innerSL ℝ (radialDirection (fiberMap k p z))).comp (fiberMap k p)

theorem radius_hasFDerivAt {k p : ℕ} {z : Space (k + p)} (hz : fiberMap k p z ≠ 0) :
    HasFDerivAt (fun y => ‖fiberMap k p y‖) (radiusDerivative z) z := by
  have h := ((fiberMap k p).hasFDerivAt (x := z)).norm_sq.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have he : (1 / (2 * ‖fiberMap k p z‖)) •
      (2 • (innerSL ℝ (fiberMap k p z)).comp (fiberMap k p)) = radiusDerivative z := by
    ext v
    simp only [radiusDerivative, radialDirection, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    field_simp
    simp
  simpa only [Real.sqrt_sq (norm_nonneg _), he] using h

def sampleDerivative {k p : ℕ} (z : Space (k + p)) (ω : Polar.UnitSphere p) :
    Space (k + p) →L[ℝ] Space (k + p) :=
  (coordinates k p).symm.toContinuousLinearMap.comp
    ((baseMap k p).prod ((radiusDerivative z).smulRight (ω : Space p)))

theorem sphericalSample_hasFDerivAt {k p : ℕ} {z : Space (k + p)}
    (hz : fiberMap k p z ≠ 0) (ω : Polar.UnitSphere p) :
    HasFDerivAt (sphericalSample ω) (sampleDerivative z ω) z := by
  exact (coordinates k p).symm.hasFDerivAt.comp z
    ((baseMap k p).hasFDerivAt.prodMk ((radius_hasFDerivAt hz).smul_const (ω : Space p)))

theorem sampleDerivative_coordinates {k p : ℕ} (z v : Space (k + p))
    (ω : Polar.UnitSphere p) :
    coordinates k p (sampleDerivative z ω v) =
      (baseMap k p v, inner ℝ (radialDirection (fiberMap k p z)) (fiberMap k p v) •
        (ω : Space p)) := by
  change coordinates k p ((coordinates k p).symm _) = _
  exact (coordinates k p).apply_symm_apply _

theorem sampleDerivative_angle_continuous {k p : ℕ} (z : Space (k + p)) :
    Continuous (sampleDerivative z) := by
  have hc : Continuous (fun ω : Polar.UnitSphere p =>
      (baseMap k p, (radiusDerivative z).smulRight (ω : Space p))) := by fun_prop
  exact continuous_const.clm_comp
    ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space (k + p))
      (F := Space k) (G := Space p) ℝ).continuous.comp hc)

end HotSpots.Barrel
