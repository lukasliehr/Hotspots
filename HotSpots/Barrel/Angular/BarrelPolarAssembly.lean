import HotSpots.Barrel.Geometry.BarrelCoordinates
import HotSpots.Gaussian.PolarAssembly

/-! Base/physical-radius/angle coordinates for the actual barrel. The radius
remains an integration coordinate, independent of the moving boundary. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace HotSpots.Barrel

def angularReorder (k p : ℕ) :
    (Space k × Polar.PositiveRadius) × Polar.UnitSphere p ≃ᵐ
      Space k × (Polar.UnitSphere p × Polar.PositiveRadius) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl (Space k)).prodCongr MeasurableEquiv.prodComm)

theorem angularReorder_preserving (k p : ℕ) :
    MeasurePreserving (angularReorder k p)
      (((volume : Measure (Space k)).prod (Polar.radialBase p)).prod
        (volume : Measure (Space p)).toSphere)
      ((volume : Measure (Space k)).prod
        ((volume : Measure (Space p)).toSphere.prod (Polar.radialBase p))) :=
  ((MeasurePreserving.id (volume : Measure (Space k))).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc volume (Polar.radialBase p) (volume : Measure (Space p)).toSphere)

def physicalRadialMeasure (k p : ℕ) : Measure (Space k × Polar.PositiveRadius) :=
  Polar.surfaceMass p • ((volume : Measure (Space k)).prod (Polar.radialBase p))

instance physicalRadialMeasure_sFinite (k p : ℕ) : SFinite (physicalRadialMeasure k p) := by
  unfold physicalRadialMeasure
  infer_instance

def angularAssembly (k p : ℕ) (z : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :
    Space (k + p) := (coordinates k p).symm (z.1.1, z.1.2.1 • (z.2 : Space p))

theorem angularAssembly_eq (k p : ℕ) :
    angularAssembly k p = (coordinates k p).symm ∘ Prod.map id (Polar.assembly p) ∘ angularReorder k p := rfl

theorem angularAssembly_preserving {k p : ℕ} (hp : 0 < p) :
    MeasurePreserving (angularAssembly k p)
      ((physicalRadialMeasure k p).prod (Polar.sphereProbability p)) volume := by
  have h := (coordinates_symm_preserving k p).comp
    (((MeasurePreserving.id (volume : Measure (Space k))).prod
      (Polar.assembly_measurePreserving hp)).comp (angularReorder_preserving k p))
  rw [angularAssembly_eq, physicalRadialMeasure, Measure.prod_smul_left,
    ← Measure.prod_smul_right, ← Polar.sphereMeasure_eq hp]
  exact h

theorem angularAssembly_measurable {k p : ℕ} (hp : 0 < p) : Measurable (angularAssembly k p) :=
  (angularAssembly_preserving (k := k) hp).measurable

theorem angularAssembly_measurableEmbedding (k p : ℕ) : MeasurableEmbedding (angularAssembly k p) := by
  rw [angularAssembly_eq]
  exact (coordinates k p).symm.toHomeomorph.measurableEmbedding.comp
    ((MeasurableEmbedding.id.prodMap (Polar.assembly_measurableEmbedding p)).comp
      (angularReorder k p).measurableEmbedding)

theorem angularAssembly_coordinates (k p : ℕ)
    (z : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :
    coordinates k p (angularAssembly k p z) = (z.1.1, z.1.2.1 • (z.2 : Space p)) :=
  (coordinates k p).apply_symm_apply _

theorem angularAssembly_radius (k p : ℕ)
    (z : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :
    ‖(coordinates k p (angularAssembly k p z)).2‖ = z.1.2.1 := by
  rw [angularAssembly_coordinates]
  exact Polar.assembly_norm p (z.2, z.1.2)

end HotSpots.Barrel
