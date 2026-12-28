import HotSpots.Barrel.Geometry.BarrelGeometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Exact volume and norm under the barrel's original block coordinates. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Barrel

theorem coordinates_preserving (k p : ℕ) :
    MeasurePreserving (coordinates k p) volume volume :=
  (WithLp.volume_preserving_ofLp (Space k) (Space p)).comp
    ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin k ⊕ Fin p => ℝ)).measurePreserving.comp
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).measurePreserving)

theorem coordinates_symm_preserving (k p : ℕ) :
    MeasurePreserving (coordinates k p).symm volume volume := by
  have h := (coordinates k p).toHomeomorph.toMeasurableEquiv.measurePreserving_symm volume
  change MeasurePreserving (coordinates k p).symm (Measure.map (coordinates k p) volume) volume at h
  rwa [(coordinates_preserving k p).map_eq] at h

theorem coordinates_restrict {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ) :
    MeasurePreserving (coordinates k p) (volume.restrict (domain p D R))
      (volume.restrict (openBarrel D R)) := by
  refine ⟨(coordinates k p).continuous.measurable, ?_⟩
  have h := (coordinates k p).toHomeomorph.toMeasurableEquiv.restrict_map volume (openBarrel D R)
  change (Measure.map (coordinates k p) volume).restrict (openBarrel D R) =
    Measure.map (coordinates k p) (volume.restrict (domain p D R)) at h
  rw [← h, (coordinates_preserving k p).map_eq]

end HotSpots.Barrel
