import HotSpots.Foundations.SphereProbability
import HotSpots.Foundations.PushforwardDensity

/-! The actual polar assembly map and transport of every measurable radial density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Function
open scoped ENNReal

namespace HotSpots.Polar

def radialBase (d : ℕ) : Measure PositiveRadius := Measure.volumeIoiPow (d - 1)

instance radialBase_sigmaFinite (d : ℕ) : SigmaFinite (radialBase d) := by
  unfold radialBase
  infer_instance

def assembly (d : ℕ) (z : UnitSphere d × PositiveRadius) : Space d := z.2.1 • z.1.1

theorem assembly_measurableEmbedding (d : ℕ) : MeasurableEmbedding (assembly d) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Space d)).compl).comp
    (homeomorphUnitSphereProd (Space d)).symm.measurableEmbedding

theorem assembly_norm (d : ℕ) (z : UnitSphere d × PositiveRadius) : ‖assembly d z‖ = z.2.1 := by
  have hw : ‖(z.1 : Space d)‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using z.1.2
  simp only [assembly, norm_smul, Real.norm_eq_abs, abs_of_pos z.2.2.out, hw, mul_one]

theorem assembly_ne_zero (d : ℕ) (z : UnitSphere d × PositiveRadius) : assembly d z ≠ 0 := by
  apply norm_pos_iff.mp
  rw [assembly_norm]
  exact z.2.2

theorem assembly_measurePreserving {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (assembly d)
      ((volume : Measure (Space d)).toSphere.prod (radialBase d)) volume := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hp := MeasurePreserving.symm (homeomorphUnitSphereProd (Space d)).toMeasurableEquiv
    (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  have hsub : MeasurePreserving (Subtype.val : ({0}ᶜ : Set (Space d)) → Space d)
      (volume.comap Subtype.val) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe (measurableSet_singleton (0 : Space d)).compl,
      restrict_compl_singleton]
  have hh := hsub.comp hp
  have he : (Subtype.val ∘ (homeomorphUnitSphereProd (Space d)).toMeasurableEquiv.symm) =
      assembly d := by funext z; rfl
  rw [he] at hh
  simpa only [Space, finrank_euclideanSpace_fin, radialBase] using hh

theorem rawProduct_eq {d : ℕ} (hd : 0 < d) :
    (volume : Measure (Space d)).toSphere.prod (radialBase d) =
      surfaceMass d • ((sphereProbability d).prod (radialBase d)) := by
  rw [sphereMeasure_eq hd, Measure.prod_smul_left]

theorem radial_density_assembly_map {d : ℕ} (hd : 0 < d) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (((volume : Measure (Space d)).toSphere).prod
      ((radialBase d).withDensity (fun r => g r.1))).map (assembly d) =
      volume.withDensity (fun x : Space d => g ‖x‖) := by
  have ht := MeasureTransport.withDensity_map (assembly_measurePreserving hd)
    (hg.comp continuous_norm.measurable)
  change MeasurePreserving (assembly d)
    (((volume : Measure (Space d)).toSphere.prod (radialBase d)).withDensity
      (fun z => g ‖assembly d z‖)) (volume.withDensity (fun x : Space d => g ‖x‖)) at ht
  have he : (fun z : UnitSphere d × PositiveRadius => g ‖assembly d z‖) =
      fun z => g z.2.1 := by funext z; rw [assembly_norm]
  rw [he] at ht
  have hgR : Measurable (fun r : PositiveRadius => g r.1) := hg.comp measurable_subtype_coe
  rw [prod_withDensity_right hgR]
  exact ht.map_eq

def radialMeasure (d : ℕ) (g : ℝ → ℝ≥0∞) : Measure PositiveRadius :=
  surfaceMass d • (radialBase d).withDensity (fun r => g r.1)

instance radialMeasure_sFinite (d : ℕ) (g : ℝ → ℝ≥0∞) : SFinite (radialMeasure d g) := by
  unfold radialMeasure
  infer_instance

theorem normalized_radial_assembly_map {d : ℕ} (hd : 0 < d) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ((sphereProbability d).prod (radialMeasure d g)).map (assembly d) =
      volume.withDensity (fun x : Space d => g ‖x‖) := by
  rw [radialMeasure, Measure.prod_smul_right, ← Measure.prod_smul_left, ← sphereMeasure_eq hd]
  exact radial_density_assembly_map hd hg

end HotSpots.Polar
