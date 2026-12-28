import HotSpots.Barrel.Angular.BarrelPolarMeasure
import HotSpots.Barrel.RadialSpectrum.FiberwiseRadialDensity
import HotSpots.Gaussian.PolarRadialDensity

/-! The positive-radius polar measure, embedded in real-radius coordinates.
The complete moving boundary and the power density are retained. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace HotSpots.Barrel

def physicalValue {k : ℕ} (q : Space k × Polar.PositiveRadius) : Space k × ℝ := (q.1, q.2.1)

theorem physicalValue_embedding (k : ℕ) : MeasurableEmbedding (physicalValue (k := k)) :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

theorem radialBase_value_preserving (p : ℕ) :
    MeasurePreserving (Subtype.val : Polar.PositiveRadius → ℝ) (Polar.radialBase p)
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (r ^ (p - 1)))) := by
  have hsub : MeasurePreserving (Subtype.val : Polar.PositiveRadius → ℝ)
      (volume.comap Subtype.val) (volume.restrict (Ioi (0 : ℝ))) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioi volume⟩
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (p - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have h := MeasureTransport.withDensity_map hsub hm
  simpa only [Polar.radialBase, Measure.volumeIoiPow] using h

def realPhysicalMeasure {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : Measure (Space k × ℝ) :=
  Polar.surfaceMass p • (((volume.restrict D).prod volume).withDensity
    (MeasureTransport.radialDensity p R w))

theorem realPhysicalMeasure_density {k : ℕ} (p : ℕ) {D : Set (Space k)} (hD : MeasurableSet D)
    {R : Space k → ℝ} (hR : Measurable R) {w : Space k → ℝ≥0∞} (hw : Measurable w) :
    (Polar.surfaceMass p • ((volume : Measure (Space k)).prod
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (r ^ (p - 1)))))).withDensity
      ({q : Space k × ℝ | q.1 ∈ D ∧ q.2 < R q.1}.indicator (fun q => w q.1)) =
        realPhysicalMeasure p D R w := by
  have hg : Measurable ({q : Space k × ℝ | q.1 ∈ D ∧ q.2 < R q.1}.indicator (fun q => w q.1)) :=
    (hw.comp measurable_fst).indicator
      ((hD.preimage measurable_fst).inter (measurableSet_lt measurable_snd (hR.comp measurable_fst)))
  have hpow : Measurable (fun q : Space k × ℝ => ENNReal.ofReal (q.2 ^ (p - 1))) :=
    (measurable_snd.pow_const _).ennreal_ofReal
  have hpow' : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (p - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [withDensity_smul_measure, prod_withDensity_right hpow',
    ← withDensity_mul _ hpow hg]
  have hp : (volume : Measure (Space k)).prod (volume.restrict (Ioi (0 : ℝ))) =
      ((volume : Measure (Space k)).prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := (volume : Measure (Space k))) (ν := (volume : Measure ℝ)) univ (Ioi 0))
  rw [hp, ← withDensity_indicator (MeasurableSet.univ.prod measurableSet_Ioi),
    realPhysicalMeasure, Measure.restrict_prod_eq_prod_univ,
    ← withDensity_indicator (hD.prod MeasurableSet.univ)]
  congr 2
  funext q
  by_cases hx : q.1 ∈ D <;> by_cases hr : 0 < q.2 <;> by_cases ht : q.2 < R q.1 <;>
    simp [MeasureTransport.radialDensity, MeasureTransport.radialWindow, hx, hr, ht, mul_comm]

theorem physicalValue_preserving {k : ℕ} (p : ℕ) {D : Set (Space k)} (hD : MeasurableSet D)
    {R : Space k → ℝ} (hR : Measurable R) {w : Space k → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving physicalValue (weightedPhysicalMeasure p D R w) (realPhysicalMeasure p D R w) := by
  have hb := (MeasurePreserving.id (volume : Measure (Space k))).prod (radialBase_value_preserving p)
  have hs : MeasurePreserving physicalValue (physicalRadialMeasure k p)
      (Polar.surfaceMass p • ((volume : Measure (Space k)).prod
        ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (r ^ (p - 1)))))) := by
    refine ⟨hb.measurable, ?_⟩
    rw [physicalRadialMeasure, Measure.map_smul]
    exact congrArg (fun μ => Polar.surfaceMass p • μ) hb.map_eq
  have hg : Measurable ({q : Space k × ℝ | q.1 ∈ D ∧ q.2 < R q.1}.indicator (fun q => w q.1)) :=
    (hw.comp measurable_fst).indicator
      ((hD.preimage measurable_fst).inter (measurableSet_lt measurable_snd (hR.comp measurable_fst)))
  have h := MeasureTransport.withDensity_map hs hg
  rw [realPhysicalMeasure_density p hD hR hw] at h
  convert h using 1
  unfold weightedPhysicalMeasure
  congr 1

theorem weightedPhysicalMeasure_congr_radius {k : ℕ} (p : ℕ) (D : Set (Space k))
    {R S : Space k → ℝ} (hRS : ∀ x ∈ D, R x = S x) (w : Space k → ℝ≥0∞) :
    weightedPhysicalMeasure p D R w = weightedPhysicalMeasure p D S w := by
  have he : physicalRegion D R = physicalRegion D S := by
    ext q
    change q.1 ∈ D ∧ q.2.1 < R q.1 ↔ q.1 ∈ D ∧ q.2.1 < S q.1
    by_cases hx : q.1 ∈ D
    · rw [hRS q.1 hx]
    · simp [hx]
  simp only [weightedPhysicalMeasure, physicalDensity, he]

end HotSpots.Barrel
