import HotSpots.Sobolev.Cylinder.SlabIntegration

/-! Splitting restricted cylinder volume at an axial interface. The
interface contributes zero measure, so its representative values are free. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

theorem RealLine.interval_measure_split {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    volume.restrict (Ioo a b) = volume.restrict (Ioo a c) + volume.restrict (Ioo c b) := by
  simp_rw [restrict_Ioo_eq_restrict_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hac hcb,
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

namespace Cylinder

theorem slab_measure_split {n : ℕ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (B : Set (Space n)) :
    volume.restrict (slab a b B) = volume.restrict (slab a c B) + volume.restrict (slab c b B) := by
  rw [← (point_slab_restrict a b B).map_eq, RealLine.interval_measure_split hac hcb,
    Measure.add_prod, Measure.map_add _ _ (point n).continuous.measurable,
    (point_slab_restrict a c B).map_eq, (point_slab_restrict c b B).map_eq]

theorem slab_memLp_of_halves {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {a c b : ℝ} {B : Set (Space n)} (hac : a ≤ c) (hcb : c ≤ b) {f : Space (n + 1) → E}
    (hl : MemLp f 2 (volume.restrict (slab a c B)))
    (hr : MemLp f 2 (volume.restrict (slab c b B))) : MemLp f 2 (volume.restrict (slab a b B)) := by
  rw [slab_measure_split hac hcb B]
  apply (memLp_two_iff_integrable_sq_norm (hl.1.add_measure hr.1)).mpr
  exact hl.norm.integrable_sq.add_measure hr.norm.integrable_sq

theorem slab_integral_split {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c b : ℝ} {B : Set (Space n)} (hac : a ≤ c) (hcb : c ≤ b) {f : Space (n + 1) → E}
    (hl : IntegrableOn f (slab a c B)) (hr : IntegrableOn f (slab c b B)) :
    (∫ z in slab a b B, f z) = (∫ z in slab a c B, f z) + ∫ z in slab c b B, f z := by
  rw [slab_measure_split hac hcb B, integral_add_measure hl hr]

end Cylinder
end HotSpots
