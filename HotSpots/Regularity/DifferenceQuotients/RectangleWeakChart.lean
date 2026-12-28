import HotSpots.Regularity.DifferenceQuotients.RectangleCylinderChart
import HotSpots.Sobolev.Cylinder.WeakTranslation

/-! Exact weak-pair and restricted-volume transport in a rectangular coordinate chart. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ}

theorem chart_weak {lo hi : Fin (n + 1) → ℝ} {f : Space (n + 1) → ℝ}
    {G : Space (n + 1) → Space (n + 1)} (hf : HasH1Gradient (box lo hi) f G) (a : Fin (n + 1)) :
    HasH1Gradient (Cylinder.domain (hi a - lo a) (box (transverseLower a lo) (transverseUpper a hi)))
      (fun x => f (chart a lo x)) (fun x => (coordinateSwap a).symm (G (chart a lo x))) := by
  have hp := (hf.orthogonal_pullback (coordinateSwap a)).translate (lo a • Cylinder.axis n)
  change HasH1Gradient (chart a lo ⁻¹' box lo hi)
    (fun x => f (chart a lo x)) (fun x => (coordinateSwap a).symm (G (chart a lo x))) at hp
  rwa [chart_box] at hp

theorem chart_symm_preserving (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) :
    MeasurePreserving (chart a lo).symm volume volume := by
  have h := (chart a lo).toMeasurableEquiv.measurePreserving_symm volume
  change MeasurePreserving (chart a lo).symm (Measure.map (chart a lo) volume) volume at h
  rwa [(chart_preserving a lo).map_eq] at h

theorem chart_symm_restrict (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ)
    (S : Set (Space (n + 1))) :
    MeasurePreserving (chart a lo).symm (volume.restrict ((chart a lo).symm ⁻¹' S)) (volume.restrict S) := by
  refine ⟨(chart a lo).symm.continuous.measurable, ?_⟩
  have he := (chart a lo).symm.toMeasurableEquiv.restrict_map volume S
  change (Measure.map (chart a lo).symm volume).restrict S =
    Measure.map (chart a lo).symm (volume.restrict ((chart a lo).symm ⁻¹' S)) at he
  rw [← he, (chart_symm_preserving a lo).map_eq]

theorem chart_axial_gradient (a : Fin (n + 1)) (G : Space (n + 1)) :
    Cylinder.axial n ((coordinateSwap a).symm G) = inner ℝ G (EuclideanSpace.single a 1) := by
  rw [← Cylinder.inner_axis, Orthogonal.inverse_inner, coordinateSwap_axis]

theorem chart_axis_coordinate (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) (x : Space (n + 1)) :
    chart a lo x a = x 0 + lo a := by
  simp only [chart_apply, coordinateSwap, permute_apply, Equiv.symm_swap, Equiv.swap_apply_right,
    PiLp.add_apply, PiLp.smul_apply, Cylinder.axis, Cylinder.point_head, smul_eq_mul, mul_one]

theorem chart_inverse_axis (a : Fin (n + 1)) (lo : Fin (n + 1) → ℝ) (x : Space (n + 1)) :
    (chart a lo).symm x 0 = x a - lo a := by
  have he := chart_axis_coordinate a lo ((chart a lo).symm x)
  rw [Homeomorph.apply_symm_apply] at he
  linarith only [he]

end HotSpots.Rectangles
