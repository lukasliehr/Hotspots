import HotSpots.Regularity.SmoothHeat.ClassicalSlabGreen
import HotSpots.Regularity.DifferenceQuotients.RectangleWeakChart
import HotSpots.Regularity.DifferenceQuotients.SmoothVolumePullback

/-! Integration by parts in each actual Euclidean rectangle coordinate,
including both classical face values and dimension-one rectangles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Rectangles
variable {n : ℕ} {lo hi : Fin (n + 1) → ℝ}

theorem chart_contDiff (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) :
    ContDiff ℝ ∞ (chart a lo) :=
  (coordinateSwap a).toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.add contDiff_const)

theorem chart_directional {f : Space (n + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) (z : Space (n + 1)) :
    fderiv ℝ (f ∘ chart a lo) z (Cylinder.axis n) =
      fderiv ℝ f (chart a lo z) (EuclideanSpace.single a 1) := by
  have hT : HasFDerivAt (chart a lo)
      (coordinateSwap a).toContinuousLinearEquiv.toContinuousLinearMap z := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using!
      ((coordinateSwap a).toContinuousLinearEquiv.hasFDerivAt.comp z
        ((hasFDerivAt_id z).add_const (lo a • Cylinder.axis n)))
  have h := ((hf.differentiable (by norm_num) (chart a lo z)).hasFDerivAt).comp z hT
  rw [h.fderiv]
  change fderiv ℝ f (chart a lo z) (coordinateSwap a (Cylinder.axis n)) = _
  rw [coordinateSwap_axis]

def facePoint (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) (t : ℝ)
    (y : Space n) : Space (n + 1) := chart a lo (Cylinder.point n (t - lo a, y))

theorem facePoint_coordinate (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ)
    (t : ℝ) (y : Space n) : facePoint a lo t y a = t := by
  rw [facePoint, chart_axis_coordinate, Cylinder.point_head]
  ring

theorem rectangle_coordinate_green (hbox : ∀ i, lo i < hi i)
    (a : Fin (n + 1)) {f φ : Space (n + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) :
    (∫ x in box lo hi, fderiv ℝ f x (EuclideanSpace.single a 1) * φ x) =
      (∫ y in box (transverseLower a lo) (transverseUpper a hi),
        f (facePoint a lo (hi a) y) * φ (facePoint a lo (hi a) y)) -
      (∫ y in box (transverseLower a lo) (transverseUpper a hi),
        f (facePoint a lo (lo a) y) * φ (facePoint a lo (lo a) y)) -
      ∫ x in box lo hi, f x * fderiv ℝ φ x (EuclideanSpace.single a 1) := by
  let B := box (transverseLower a lo) (transverseUpper a hi)
  have hp : MeasurePreserving (chart a lo)
      (volume.restrict (Cylinder.slab 0 (hi a - lo a) B)) (volume.restrict (box lo hi)) := by
    have h := VolumePullback.preserving_restrict (chart a lo) (chart_preserving a lo) (box lo hi)
    rwa [chart_box] at h
  have hB : B.Nonempty := box_nonempty fun i => hbox (Equiv.swap 0 a i.succ)
  have hg := Cylinder.slab_axial_green_classical (sub_pos.mpr (hbox a))
    (box_open _ _) (box_bounded _ _) (box_convex _ _) hB
    (hf.comp ((chart_contDiff a lo).of_le (by simp)))
    (hφ.comp (chart_contDiff a lo)) (hcompact.comp_homeomorph (chart a lo))
  simp_rw [chart_directional hf, chart_directional (hφ.of_le (by simp))] at hg
  have hl := hp.integral_comp (chart a lo).measurableEmbedding
    (fun x => fderiv ℝ f x (EuclideanSpace.single a 1) * φ x)
  have hr := hp.integral_comp (chart a lo).measurableEmbedding
    (fun x => f x * fderiv ℝ φ x (EuclideanSpace.single a 1))
  dsimp only [Function.comp_def] at hg
  rw [hl, hr] at hg
  simpa only [facePoint, sub_self, B] using hg

end HotSpots.Rectangles
