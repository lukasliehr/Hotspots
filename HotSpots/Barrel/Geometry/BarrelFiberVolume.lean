import HotSpots.Barrel.Geometry.BarrelCoordinates
import HotSpots.Gaussian.UniformBallProbability

/-! The actual barrel marginal obtained by integrating its Euclidean balls. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped ENNReal

namespace HotSpots.Barrel

variable {k : ℕ} (p : ℕ) {D : Set (Space k)} {R : Space k → ℝ}

theorem openBarrel_fiber_volume (hD : MeasurableSet D)
    (hU : MeasurableSet (openBarrel D R : Set (Space k × Space p)))
    (hR : ∀ x ∈ D, 0 < R x) :
    Measure.map Prod.fst (volume.restrict (openBarrel D R : Set (Space k × Space p))) =
      (volume.restrict D).withDensity (fun x => ENNReal.ofReal (Polar.unitBallVolume p * R x ^ p)) := by
  ext S hS
  rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS),
    Measure.volume_eq_prod, Measure.prod_apply ((measurable_fst hS).inter hU),
    withDensity_apply _ hS, Measure.restrict_restrict hS]
  rw [← lintegral_indicator (hS.inter hD)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S ∩ D
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S ∩ (openBarrel D R : Set (Space k × Space p))) =
        ball (0 : Space p) (R x) := by
      ext w
      simp only [mem_preimage, mem_inter_iff, openBarrel, mem_ofPred_eq,
        hx.1, hx.2, true_and, mem_ball, dist_zero_right]
    rw [he, indicator_of_mem hx]
    exact Polar.ballMass_eq p (hR x hx.2)
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S ∩ (openBarrel D R : Set (Space k × Space p))) = ∅ := by
      ext w
      simp only [mem_preimage, mem_inter_iff, openBarrel, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hw => hx ⟨hw.1, hw.2.1⟩
    rw [he, measure_empty, indicator_of_notMem hx]

theorem domain_fiber_volume (ho : IsOpen D) (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x) :
    Measure.map (fun z : Space (k + p) => (coordinates k p z).1) (volume.restrict (domain p D R)) =
      (volume.restrict D).withDensity (fun x => ENNReal.ofReal (Polar.unitBallVolume p * R x ^ p)) := by
  change Measure.map (Prod.fst ∘ (coordinates k p)) (volume.restrict (domain p D R)) = _
  rw [← Measure.map_map measurable_fst (coordinates k p).continuous.measurable,
    (coordinates_restrict p D R).map_eq]
  exact openBarrel_fiber_volume p ho.measurableSet (openBarrel_isOpen ho hR).measurableSet
    (fun x hx => hpos x (subset_closure hx))

end HotSpots.Barrel
