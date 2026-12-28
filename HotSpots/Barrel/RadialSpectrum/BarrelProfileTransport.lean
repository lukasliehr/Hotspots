import HotSpots.Barrel.RadialSpectrum.BarrelProfileMeasure
import HotSpots.Barrel.RadialSpectrum.BarrelMeasurableRadius
import HotSpots.Barrel.Angular.LpEmbeddingEquivalence

/-! Normalized radial transport for a radius continuous only on the closed
base. Its harmless measurable extension adds no global regularity assumption. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

def physicalProbability {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : Measure (Space k × Polar.PositiveRadius) :=
  (weightedPhysicalMeasure p D R w univ)⁻¹ • weightedPhysicalMeasure p D R w

def weightedProbability {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : Measure (Space (k + p)) :=
  (weightedVolume p D R w univ)⁻¹ • weightedVolume p D R w

theorem profileBaseMeasure_congr_radius {k : ℕ} (p : ℕ) {D : Set (Space k)}
    (hD : MeasurableSet D) {R S : Space k → ℝ} (hRS : ∀ x ∈ D, R x = S x)
    (w : Space k → ℝ≥0∞) : profileBaseMeasure p D R w = profileBaseMeasure p D S w := by
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  rw [hRS x hx]

theorem profileBaseProbability_congr_radius {k : ℕ} (p : ℕ) {D : Set (Space k)}
    (hD : MeasurableSet D) {R S : Space k → ℝ} (hRS : ∀ x ∈ D, R x = S x)
    (w : Space k → ℝ≥0∞) : profileBaseProbability p D R w = profileBaseProbability p D S w := by
  simp only [profileBaseProbability, profileBaseMeasure_congr_radius p hD hRS w]

variable {k p : ℕ} (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hpos : ∀ x ∈ D, 0 < R x) {w : Space k → ℝ≥0∞} (hw : Measurable w)

include ho hR hw in
theorem physicalValue_interior_preserving :
    MeasurePreserving physicalValue (physicalProbability p D R w)
      ((realPhysicalMeasure p D (interiorRadius D R) w univ)⁻¹ •
        realPhysicalMeasure p D (interiorRadius D R) w) := by
  have h := MeasureProbability.preserving_normalized
    (physicalValue_preserving p ho.measurableSet (interiorRadius_measurable ho hR) hw)
  have he := weightedPhysicalMeasure_congr_radius p D
    (fun _ hx => interiorRadius_eq (R := R) hx) w
  rw [he] at h
  exact h

include hp ho hR hpos hw in
theorem profileScale_interior_preserving :
    MeasurePreserving (MeasureTransport.fiberScale (interiorRadius D R))
      ((profileBaseProbability p D R w).prod (beta p))
      ((realPhysicalMeasure p D (interiorRadius D R) w univ)⁻¹ •
        realPhysicalMeasure p D (interiorRadius D R) w) := by
  have h := profileScale_normalized_preserving hp D (interiorRadius_measurable ho hR)
    (interiorRadius_pos hpos) hw
  have he := profileBaseProbability_congr_radius p ho.measurableSet
    (fun _ hx => interiorRadius_eq (R := R) hx) w
  rw [he] at h
  exact h

include hp ho hR hw in
theorem probability_angularAssembly_preserving :
    MeasurePreserving (angularAssembly k p)
      ((physicalProbability p D R w).prod (Polar.sphereProbability p)) (weightedProbability p D R w) := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  have h := MeasureProbability.preserving_normalized (weighted_angularAssembly_preserving hp ho hR hw)
  rw [MeasureProbability.normalize_prod_probability] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialProfileEquiv : Lp E 2 (physicalProbability p D R w) ≃ₗᵢ[ℝ]
    Lp E 2 ((profileBaseProbability p D R w).prod (beta p)) := by
  let : Nonempty (Space k × Polar.PositiveRadius) := ⟨(0, ⟨1, by norm_num⟩)⟩
  exact (MeasureTransport.pullbackEquiv (physicalValue_interior_preserving ho hR hw)
    (physicalValue_embedding k)).symm.trans
      (MeasureTransport.pullbackEquiv (profileScale_interior_preserving hp ho hR hpos hw)
        (MeasureTransport.fiberScaleEquiv (interiorRadius_measurable ho hR)
          (fun x => (interiorRadius_pos hpos x).ne')).measurableEmbedding)

def probabilityPolarEquiv : Lp E 2 (weightedProbability p D R w) ≃ₗᵢ[ℝ]
    Lp E 2 ((physicalProbability p D R w).prod (Polar.sphereProbability p)) := by
  let : Nonempty ((Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :=
    ⟨((0, ⟨1, by norm_num⟩), Polar.baseDirection hp)⟩
  exact MeasureTransport.pullbackEquiv (probability_angularAssembly_preserving hp ho hR hw)
    (angularAssembly_measurableEmbedding k p)

end HotSpots.Barrel
