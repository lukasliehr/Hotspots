import HotSpots.Barrel.RadialSpectrum.BarrelProfileAssembly

/-! The actual L2 inverse reconstructs every profile on almost every
radius and angle. Radial barrel functions therefore have an exact a.e.
representation in the normalized geometric coordinates. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  {w : Space k → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (weightedVolume p D R w)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local instance radialReconstruction_sphere_probability : IsProbabilityMeasure (Polar.sphereProbability p) :=
  Polar.sphereProbability_isProbability (NeZero.pos p)

theorem radialScalarInverse_polar (g : Lp E 2 ((profileBaseProbability p D R w).prod (beta p))) :
    polarEquiv hp ho hR hw (radialScalarInverse hp ho hR hpos hw g) =
      ProductAverage.liftMap (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
        ((physicalProfileEquiv hp ho hR hpos hw).symm g) :=
  (polarEquiv hp ho hR hw).apply_symm_apply _

theorem radialScalarInverse_assembly_ae (g : Lp E 2 ((profileBaseProbability p D R w).prod (beta p))) :
    (fun q => radialScalarInverse hp ho hR hpos hw g (profileAssembly D R q)) =ᵐ[
      ((profileBaseProbability p D R w).prod (beta p)).prod (Polar.sphereProbability p)] (fun q => g q.1) := by
  have h₁ := polarEquiv_ae hp ho hR hw (radialScalarInverse hp ho hR hpos hw g)
  rw [radialScalarInverse_polar] at h₁
  have h₂ := ProductAverage.liftMap_ae (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    ((physicalProfileEquiv hp ho hR hpos hw).symm g)
  have ha := ((profilePoint_preserving hp ho hR hpos hw).prod
    (MeasurePreserving.id (Polar.sphereProbability p))).quasiMeasurePreserving.ae_eq (h₁.symm.trans h₂)
  have hb := physicalProfileEquiv_ae hp ho hR hpos hw ((physicalProfileEquiv hp ho hR hpos hw).symm g)
  rw [(physicalProfileEquiv hp ho hR hpos hw).apply_symm_apply] at hb
  have hc := (measurePreserving_fst (μ := (profileBaseProbability p D R w).prod (beta p))
    (ν := Polar.sphereProbability p)).quasiMeasurePreserving.ae_eq hb
  filter_upwards [ha, hc] with q hq hq'
  exact hq.trans hq'.symm

theorem radialScalarMap_reconstruct (F : Lp E 2 (weightedVolume p D R w))
    (hF : angularProjection hp ho hR hw F = F) :
    (fun q => F ((coordinates k p).symm (q.1.1, (R q.1.1 * q.1.2) • (q.2 : Space p)))) =ᵐ[
      ((profileBaseProbability p D R w).prod (beta p)).prod (Polar.sphereProbability p)]
      (fun q => radialScalarMap hp ho hR hpos hw F q.1) := by
  have h := radialScalarInverse_assembly_ae hp ho hR hpos hw (radialScalarMap hp ho hR hpos hw F)
  rw [radialScalarInverse_map, hF] at h
  have hr := (Measure.quasiMeasurePreserving_fst
    (μ := (profileBaseProbability p D R w).prod (beta p)) (ν := Polar.sphereProbability p)).ae
      (profileProbability_ae_region hp ho.measurableSet R w)
  filter_upwards [h, hr] with q hq hreg
  rw [profileAssembly_apply hreg.1 (mul_pos (hpos q.1.1 hreg.1) hreg.2.1)] at hq
  exact hq

end HotSpots.Barrel
