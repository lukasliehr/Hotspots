import HotSpots.Foundations.SlabIntegration
import HotSpots.Foundations.CylinderTransverseLift
import HotSpots.Foundations.OrdinaryNeumannHeatLift
import HotSpots.Foundations.NeumannHeatScaling

/-! Normalizing only the axial marginal makes transverse projection measure preserving. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace HotSpots.SlabTransverse
open Cylinder WeightedSobolev
variable {n : ℕ} {a b : ℝ} (hab : a < b) (B : Set (Space n))

def scale : ℝ≥0 := (Real.toNNReal (b - a))⁻¹

include hab in
theorem scale_pos : 0 < scale (a := a) (b := b) :=
  inv_pos.mpr (Real.toNNReal_pos.mpr (sub_pos.mpr hab))

def weight : Weight (slab a b B) :=
  (OrdinaryNeumann.weight (slab a b B)).scale (scale (a := a) (b := b)) (scale_pos hab)

theorem weight_measure : (weight hab B).measure =
    (scale (a := a) (b := b) : ℝ≥0∞) • volume.restrict (slab a b B) := by
  rw [weight, BoundedWeight.measure_scale, OrdinaryNeumann.weight, BoundedWeight.one_measure]

def axialMeasure : Measure ℝ :=
  (scale (a := a) (b := b) : ℝ≥0∞) • volume.restrict (Ioo a b)

include hab in
theorem axial_probability : IsProbabilityMeasure (axialMeasure (a := a) (b := b)) where
  measure_univ := by
    rw [axialMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo]
    change (↑(Real.toNNReal (b - a))⁻¹ : ℝ≥0∞) * ENNReal.ofReal (b - a) = 1
    rw [ENNReal.coe_inv (Real.toNNReal_pos.mpr (sub_pos.mpr hab)).ne']
    change (ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (b - a) = 1
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top

theorem coordinate_preserving : MeasurePreserving (coordinate n) (weight hab B).measure
    ((axialMeasure (a := a) (b := b)).prod (volume.restrict B)) := by
  refine ⟨(coordinate n).continuous.measurable, ?_⟩
  rw [weight_measure, Measure.map_smul, (coordinate_slab_restrict a b B).map_eq,
    axialMeasure, Measure.prod_smul_left]

theorem transverse_preserving : MeasurePreserving (transverse n) (weight hab B).measure
    (OrdinaryNeumann.weight B).measure := by
  haveI := axial_probability hab
  have h := (measurePreserving_snd (μ := axialMeasure (a := a) (b := b))
    (ν := volume.restrict B)).comp (coordinate_preserving hab B)
  rw [OrdinaryNeumann.weight, BoundedWeight.one_measure]
  convert h using 1
  ext z i
  rfl

end HotSpots.SlabTransverse
