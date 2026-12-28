import HotSpots.Sobolev.Cylinder.CylinderGeometry
import HotSpots.Sobolev.Interval.IntervalRepresentative
import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-! The axial component of the original Euclidean gradient is the classical
derivative of each smooth cylinder section. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Cylinder

def axial (n : ℕ) : Space (n + 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Space n)).comp (coordinate n).toContinuousLinearMap

@[simp] theorem axial_apply (n : ℕ) (z : Space (n + 1)) : axial n z = z 0 := rfl

theorem axial_norm_le (n : ℕ) (z : Space (n + 1)) : ‖axial n z‖ ≤ ‖z‖ := norm_head_le n z

def axis (n : ℕ) : Space (n + 1) := point n (1, 0)

theorem inner_axis (n : ℕ) (z : Space (n + 1)) : inner ℝ z (axis n) = axial n z := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ, axis]

theorem point_hasDerivAt (n : ℕ) (y : Space n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => point n (s, y)) (axis n) t := by
  exact (point n).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

theorem section_contDiff {n : ℕ} {f : Space (n + 1) → ℝ} (hf : ContDiff ℝ 1 f) (y : Space n) :
    ContDiff ℝ 1 (fun s : ℝ => f (point n (s, y))) :=
  hf.comp ((point n).contDiff.comp (contDiff_id.prodMk contDiff_const))

theorem section_hasDerivAt {n : ℕ} {f : Space (n + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (y : Space n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (point n (s, y))) (axial n (gradient f (point n (t, y)))) t := by
  have h := ((hf.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp_hasDerivAt t
    (point_hasDerivAt n y t)
  simpa only [Function.comp_def, ← inner_gradient_left, inner_axis] using h

theorem section_weak_pair {n : ℕ} {A : ℝ} (hA : 0 ≤ A) {f : Space (n + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) (y : Space n) :
    RealLine.HasWeakDerivative (Ioo 0 A) (fun s => f (point n (s, y)))
      (fun s => axial n (gradient f (point n (s, y)))) := by
  have hc := section_contDiff hf y
  have hd : Continuous (fun s : ℝ => axial n (gradient f (point n (s, y)))) :=
    (axial n).continuous.comp ((continuous_gradient hf).comp
      ((point n).continuous.comp (continuous_id.prodMk continuous_const)))
  exact RealLine.weakDerivative_of_ac hA hc.contDiffOn.absolutelyContinuousOnInterval
    (RealLine.continuous_memLp_interval hc.continuous.continuousOn)
    (RealLine.continuous_memLp_interval hd.continuousOn)
    (Eventually.of_forall fun t => (section_hasDerivAt hf y t).deriv)

end HotSpots.Cylinder
