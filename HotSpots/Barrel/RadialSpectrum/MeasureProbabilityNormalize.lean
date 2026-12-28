import HotSpots.Barrel.Geometry.MeasureProbabilityMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Normalizing genuine pushforwards and products by their actual masses. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace HotSpots.MeasureProbability

theorem source_probability {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {f : α → β} (hf : MeasurePreserving f μ ν) : IsProbabilityMeasure μ := by
  constructor
  have h := congrArg (fun m : Measure β => m univ) hf.map_eq
  simpa only [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ,
    measure_univ] using h

theorem probability_left_of_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure (μ.prod ν)] : IsProbabilityMeasure μ := by
  constructor
  have h : (μ.prod ν) univ = μ univ := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := ν), mul_one]
  exact h.symm.trans (measure_univ (μ := μ.prod ν))

theorem normalize_smul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {c : ℝ≥0∞} (hc : c ≠ 0) (ht : c ≠ ∞) :
    ((c • μ) univ)⁻¹ • (c • μ) = (μ univ)⁻¹ • μ := by
  simpa only [Measure.map_id] using
    map_normalized_of_scaled (c • μ) μ measurable_id hc ht Measure.map_id

theorem preserving_normalized {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) :
    MeasurePreserving f ((μ univ)⁻¹ • μ) ((ν univ)⁻¹ • ν) := by
  refine ⟨hf.measurable, ?_⟩
  exact map_normalized_of_scaled μ ν hf.measurable one_ne_zero ENNReal.one_ne_top
    (by simpa only [one_smul] using hf.map_eq)

theorem normalize_prod_probability {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν] :
    ((μ.prod ν) univ)⁻¹ • (μ.prod ν) = ((μ univ)⁻¹ • μ).prod ν := by
  have hm : (μ.prod ν) univ = μ univ := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := ν), mul_one]
  rw [hm, Measure.prod_smul_left]

end HotSpots.MeasureProbability
