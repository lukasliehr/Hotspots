import HotSpots.Barrel.Geometry.BarrelMarginal
import HotSpots.Barrel.RadialSpectrum.BarrelProfileNormalization
import HotSpots.Barrel.RadialSpectrum.BarrelProfileAssembly
import HotSpots.Barrel.Angular.BarrelCoordinateHilbert

/-! The constant barrel weight gives exactly normalized unweighted volume.
The actual profile probability is its base-coordinate marginal. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

namespace BaseWeight

def one {k : ℕ} (D : Set (Space k)) : BaseWeight D where
  density _ := 1
  measurable := measurable_const
  lower := 1
  upper := 1
  lower_pos := by norm_num
  lower_bound := fun _ _ => le_rfl
  upper_bound := fun _ _ => le_rfl

theorem one_measure {k : ℕ} (p : ℕ) {D : Set (Space k)} (ho : IsOpen D)
    {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) :
    ((one D).onBarrel p ho hR).measure = volume.restrict (domain p D R) := by
  change (volume.restrict (domain p D R)).withDensity (fun _ => 1) = _
  simp

theorem normalized_one_measure {k : ℕ} (p : ℕ) {D : Set (Space k)} (ho : IsOpen D)
    {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hb : Bornology.IsBounded D)
    (hn : (domain p D R).Nonempty) :
    (((one D).normalized p ho hR hb hn).onBarrel p ho hR).measure = uniformProbability p D R := by
  rw [normalized_measure, one_measure, Measure.restrict_apply_univ]
  rfl

end BaseWeight

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]

include hp ho hR hpos hw in
theorem profileBase_preserving : MeasurePreserving (baseMap k p)
    (weightedVolume p D R w) (profileBaseProbability p D R w) := by
  let ν := profileBaseProbability p D R w
  let σ := Polar.sphereProbability p
  letI : IsProbabilityMeasure σ := Polar.sphereProbability_isProbability hp
  have ha := profileAssembly_preserving hp ho hR hpos hw
  have hfst : MeasurePreserving (fun q : (Space k × ℝ) × Polar.UnitSphere p => q.1.1)
      ((ν.prod (beta p)).prod σ) ν :=
    (measurePreserving_fst (μ := ν) (ν := beta p)).comp
      (measurePreserving_fst (μ := ν.prod (beta p)) (ν := σ))
  refine ⟨(baseMap k p).measurable, ?_⟩
  rw [← ha.map_eq, Measure.map_map (baseMap k p).measurable ha.measurable]
  calc
    _ = Measure.map (fun q : (Space k × ℝ) × Polar.UnitSphere p => q.1.1)
        ((ν.prod (beta p)).prod σ) := by
      apply Measure.map_congr
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν.prod (beta p)) (ν := σ)).ae
        (profileProbability_ae_region hp ho.measurableSet R w)] with q hq
      change baseMap k p (profileAssembly D R q) = q.1.1
      rw [profileAssembly_apply hq.1 (mul_pos (hpos _ hq.1) hq.2.1), baseMap_apply,
        (coordinates k p).apply_symm_apply]
    _ = ν := hfst.map_eq

end HotSpots.Barrel
