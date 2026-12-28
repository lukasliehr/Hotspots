import HotSpots.Sobolev.Cylinder.CylinderSlab

/-! Exact volume and Fubini identities for cylinders with arbitrary endpoints. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ}

theorem coordinate_slab_restrict (a b : ℝ) (B : Set (Space n)) :
    MeasurePreserving (coordinate n) (volume.restrict (slab a b B))
      ((volume.restrict (Ioo a b)).prod (volume.restrict B)) := by
  refine ⟨(coordinate n).continuous.measurable, ?_⟩
  have h := (coordinate n).toHomeomorph.toMeasurableEquiv.restrict_map volume (Ioo a b ×ˢ B)
  change (Measure.map (coordinate n) volume).restrict (Ioo a b ×ˢ B) =
    Measure.map (coordinate n) (volume.restrict (slab a b B)) at h
  rw [← h, (coordinate_preserving n).map_eq]
  exact (Measure.prod_restrict (μ := volume) (ν := volume) (Ioo a b) B).symm

theorem point_slab_restrict (a b : ℝ) (B : Set (Space n)) :
    MeasurePreserving (point n) ((volume.restrict (Ioo a b)).prod (volume.restrict B))
      (volume.restrict (slab a b B)) := by
  have h := (coordinate n).toHomeomorph.toMeasurableEquiv.measurePreserving_symm
    (volume.restrict (slab a b B))
  change MeasurePreserving (point n) (Measure.map (coordinate n) (volume.restrict (slab a b B))) _ at h
  rwa [(coordinate_slab_restrict a b B).map_eq] at h

theorem integral_point_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (B : Set (Space n)) (f : Space (n + 1) → E) :
    (∫ z, f (point n z) ∂(volume.restrict (Ioo a b)).prod (volume.restrict B)) =
      ∫ z in slab a b B, f z :=
  (point_slab_restrict a b B).integral_comp (point n).toHomeomorph.measurableEmbedding f

theorem slab_integral_fibers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {B : Set (Space n)} {f : Space (n + 1) → E}
    (hf : IntegrableOn f (slab a b B)) :
    (∫ z in slab a b B, f z) = ∫ y in B, ∫ x in Ioo a b, f (point n (x, y)) := by
  rw [← integral_point_slab a b B f]
  exact integral_prod_symm _ ((point_slab_restrict a b B).integrable_comp_of_integrable hf)

theorem slab_fiber_integral_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {B : Set (Space n)} {f : Space (n + 1) → E}
    (hf : IntegrableOn f (slab a b B)) :
    IntegrableOn (fun y => ∫ x in Ioo a b, f (point n (x, y))) B :=
  ((point_slab_restrict a b B).integrable_comp_of_integrable hf).integral_prod_right

end HotSpots.Cylinder
