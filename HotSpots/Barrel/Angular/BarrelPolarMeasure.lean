import HotSpots.Barrel.Angular.BarrelPolarAssembly

/-! The barrel's weighted volume has an actual product polar measure, with
all moving-boundary dependence confined to the physical-radius measure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

def physicalRegion {k : ℕ} (D : Set (Space k)) (R : Space k → ℝ) :
    Set (Space k × Polar.PositiveRadius) := {q | q.1 ∈ D ∧ q.2.1 < R q.1}

theorem physicalRegion_isOpen {k : ℕ} {D : Set (Space k)} (ho : IsOpen D)
    {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) : IsOpen (physicalRegion D R) := by
  have hc : Continuous (fun q : Space k × Polar.PositiveRadius => (q.1, q.2.1)) := by fun_prop
  have h := (openBarrel_isOpen (F := ℝ) ho hR).preimage hc
  have he : (fun q : Space k × Polar.PositiveRadius => (q.1, q.2.1)) ⁻¹'
      (openBarrel D R : Set (Space k × ℝ)) = physicalRegion D R := by
    ext q
    simp only [openBarrel, physicalRegion, mem_preimage, mem_ofPred_eq,
      Real.norm_eq_abs, abs_of_pos q.2.2.out]
  rwa [he] at h

def physicalDensity {k : ℕ} (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : Space k × Polar.PositiveRadius → ℝ≥0∞ :=
  (physicalRegion D R).indicator (fun q => w q.1)

def weightedPhysicalMeasure {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : Measure (Space k × Polar.PositiveRadius) :=
  (physicalRadialMeasure k p).withDensity (physicalDensity D R w)

instance weightedPhysicalMeasure_sFinite {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : SFinite (weightedPhysicalMeasure p D R w) := by
  unfold weightedPhysicalMeasure
  infer_instance

def weightedVolume {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : Measure (Space (k + p)) :=
  (volume.restrict (domain p D R)).withDensity (fun z => w (coordinates k p z).1)

theorem angularAssembly_mem_domain {k p : ℕ} (D : Set (Space k)) (R : Space k → ℝ)
    (z : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :
    angularAssembly k p z ∈ domain p D R ↔ z.1 ∈ physicalRegion D R := by
  change (coordinates k p (angularAssembly k p z)).1 ∈ D ∧
    ‖(coordinates k p (angularAssembly k p z)).2‖ < R (coordinates k p (angularAssembly k p z)).1 ↔ _
  rw [angularAssembly_radius, angularAssembly_coordinates]
  rfl

theorem weighted_angularAssembly_preserving {k p : ℕ} (hp : 0 < p) {D : Set (Space k)}
    (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
    {w : Space k → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving (angularAssembly k p)
      ((weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)) (weightedVolume p D R w) := by
  let g : Space (k + p) → ℝ≥0∞ :=
    (domain p D R).indicator (fun z => w (coordinates k p z).1)
  have hg : Measurable g :=
    (hw.comp (measurable_fst.comp (coordinates k p).continuous.measurable)).indicator
      (domain_open p ho hR).measurableSet
  have h := MeasureTransport.withDensity_map (angularAssembly_preserving (k := k) hp) hg
  have he : (fun z => g (angularAssembly k p z)) =
      fun z => physicalDensity D R w z.1 := by
    funext z
    by_cases hz : z.1 ∈ physicalRegion D R
    · have hmem := (angularAssembly_mem_domain D R z).mpr hz
      simp only [g, physicalDensity, indicator_of_mem hmem, indicator_of_mem hz, angularAssembly_coordinates]
    · have hmem := mt (angularAssembly_mem_domain D R z).mp hz
      simp only [g, physicalDensity, indicator_of_notMem hmem, indicator_of_notMem hz]
  rw [he, withDensity_indicator (domain_open p ho hR).measurableSet] at h
  have hd : Measurable (physicalDensity D R w) :=
    (hw.comp measurable_fst).indicator (physicalRegion_isOpen ho hR).measurableSet
  rw [weightedPhysicalMeasure, prod_withDensity_left hd]
  exact h

end HotSpots.Barrel
