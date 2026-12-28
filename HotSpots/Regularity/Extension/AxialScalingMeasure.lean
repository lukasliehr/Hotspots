import HotSpots.Regularity.Extension.AxialScaling
import HotSpots.Regularity.Extension.BoundedL2Pullback

/-! The one-coordinate change of variables has exactly the reciprocal axial
Jacobian. Restricting the source gives a bounded linear L2 pullback. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.AxialScaling
variable {n : ℕ} {D S : Set (Space (n + 1))}

theorem map_volume (t : ℝ) (ht : t ≠ 0) :
    Measure.map (linear n t) volume = ENNReal.ofReal |t⁻¹| • volume := by
  have hscale : Measure.map (Prod.map (fun s : ℝ => t * s) (id : Space n → Space n))
      (volume : Measure (ℝ × Space n)) = ENNReal.ofReal |t⁻¹| • volume := by
    change Measure.map _ ((volume : Measure ℝ).prod (volume : Measure (Space n))) = _
    rw [← Measure.map_prod_map volume volume (measurable_const_mul t) measurable_id,
      Real.map_volume_mul_left ht, Measure.map_id, Measure.prod_smul_left]
    rfl
  calc
    _ = Measure.map (Cylinder.point n)
        (Measure.map (Prod.map (fun s : ℝ => t * s) (id : Space n → Space n))
          (Measure.map (Cylinder.coordinate n) volume)) := by
      rw [Measure.map_map (measurable_const_mul t |>.prodMap measurable_id) (Cylinder.coordinate n).continuous.measurable,
        Measure.map_map (Cylinder.point n).continuous.measurable
          ((measurable_const_mul t |>.prodMap measurable_id).comp (Cylinder.coordinate n).continuous.measurable)]
      rfl
    _ = _ := by
      rw [(Cylinder.coordinate_preserving n).map_eq, hscale, Measure.map_smul,
        (Cylinder.point_preserving n).map_eq]

theorem map_restrict_preimage (t : ℝ) (ht : t ≠ 0) (D : Set (Space (n + 1))) :
    Measure.map (linear n t) (volume.restrict (linear n t ⁻¹' D)) =
      ENNReal.ofReal |t⁻¹| • volume.restrict D := by
  have he := (equiv n t ht).toHomeomorph.toMeasurableEquiv.restrict_map volume D
  change (Measure.map (linear n t) volume).restrict D = Measure.map (linear n t) (volume.restrict (linear n t ⁻¹' D)) at he
  rw [map_volume t ht, Measure.restrict_smul] at he
  exact he.symm

theorem map_restrict_le (t : ℝ) (ht : t ≠ 0) (hSD : S ⊆ linear n t ⁻¹' D) :
    Measure.map (linear n t) (volume.restrict S) ≤ ENNReal.ofReal |t⁻¹| • volume.restrict D := by
  rw [← map_restrict_preimage t ht D]
  exact Measure.map_mono (Measure.restrict_mono hSD le_rfl) (linear n t).continuous.measurable

def scalar (t : ℝ) (ht : t ≠ 0) (hSD : S ⊆ linear n t ⁻¹' D) :
    Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict S) :=
  BoundedL2Pullback.mapL (linear n t).continuous.measurable ENNReal.ofReal_ne_top (map_restrict_le t ht hSD)

theorem scalar_ae (t : ℝ) (ht : t ≠ 0) (hSD : S ⊆ linear n t ⁻¹' D) (f : Lp ℝ 2 (volume.restrict D)) :
    scalar t ht hSD f =ᵐ[volume.restrict S] fun x => f (linear n t x) :=
  BoundedL2Pullback.mapL_ae _ _ _ f

theorem scalar_congr_ae (t : ℝ) (ht : t ≠ 0) (hSD : S ⊆ linear n t ⁻¹' D)
    {f g : Space (n + 1) → ℝ} (he : f =ᵐ[volume.restrict D] g) :
    (fun x => f (linear n t x)) =ᵐ[volume.restrict S] fun x => g (linear n t x) :=
  BoundedL2Pullback.congr_ae (linear n t).continuous.measurable (map_restrict_le t ht hSD) he

end HotSpots.AxialScaling
