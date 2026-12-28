import HotSpots.Sobolev.Cylinder.SlabMeasureSplit
import HotSpots.Sobolev.Compactness.WeightRestriction

/-! Exact splitting of an arbitrary bounded weighted slab at an interior face. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Cylinder

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a ≤ c) (hcb : c ≤ b)
  (W : WeightedSobolev.Weight (slab a b B))

def leftSlabWeight : WeightedSobolev.Weight (slab a c B) :=
  W.restrictDomain (slab_mono le_rfl hcb)

def rightSlabWeight : WeightedSobolev.Weight (slab c b B) :=
  W.restrictDomain (slab_mono hac le_rfl)

theorem weighted_slab_measure_split :
    W.measure = (leftSlabWeight hcb W).measure + (rightSlabWeight hac W).measure := by
  change (volume.restrict (slab a b B)).withDensity (fun z => (W.density z : ℝ≥0∞)) =
    (volume.restrict (slab a c B)).withDensity (fun z => (W.density z : ℝ≥0∞)) +
      (volume.restrict (slab c b B)).withDensity (fun z => (W.density z : ℝ≥0∞))
  exact (congrArg (fun μ : Measure (Space (n + 1)) =>
    μ.withDensity (fun z => (W.density z : ℝ≥0∞))) (slab_measure_split hac hcb B)).trans
      (withDensity_add_measure _ _ _)

include hac in
theorem leftSlabWeight_measure_le : (leftSlabWeight hcb W).measure ≤ W.measure := by
  rw [weighted_slab_measure_split hac hcb W]
  exact Measure.le_add_right le_rfl

include hcb in
theorem rightSlabWeight_measure_le : (rightSlabWeight hac W).measure ≤ W.measure := by
  rw [weighted_slab_measure_split hac hcb W]
  exact Measure.le_add_left le_rfl

theorem weighted_slab_integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space (n + 1) → E} (hf : Integrable f W.measure) :
    (∫ z, f z ∂W.measure) = (∫ z, f z ∂(leftSlabWeight hcb W).measure) +
      ∫ z, f z ∂(rightSlabWeight hac W).measure := by
  rw [weighted_slab_measure_split hac hcb W]
  exact integral_add_measure (hf.mono_measure (leftSlabWeight_measure_le hac hcb W))
    (hf.mono_measure (rightSlabWeight_measure_le hac hcb W))

theorem weighted_slab_integral_eq_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space (n + 1) → E} (hf : Integrable f W.measure)
    (h0 : f =ᵐ[(leftSlabWeight hcb W).measure] (fun _ => 0)) :
    (∫ z, f z ∂W.measure) = ∫ z, f z ∂(rightSlabWeight hac W).measure := by
  rw [weighted_slab_integral_split hac hcb W hf, integral_congr_ae h0, integral_zero, zero_add]

end HotSpots.Cylinder
