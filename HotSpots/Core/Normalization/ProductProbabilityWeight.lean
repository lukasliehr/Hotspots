import HotSpots.Sobolev.Cylinder.CylinderCoordinates
import HotSpots.Core.Interval.IntervalProbabilityWeight
import HotSpots.Gaussian.PushforwardDensity
import HotSpots.Barrel.Angular.LpEmbeddingEquivalence

/-! The exact product of an interval weight and a transverse weight on the
Euclidean cylinder.  The coordinate map preserves both the unweighted base
measure and the weighted product measure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev

def coordinate (n : ℕ) : Space (n + 1) ≃L[ℝ] (Space 1 × Space n) :=
  (Cylinder.coordinate n).trans
    (RealLine.point.prodCongr (ContinuousLinearEquiv.refl ℝ (Space n)))

abbrev point (n : ℕ) : (Space 1 × Space n) ≃L[ℝ] Space (n + 1) := (coordinate n).symm

@[simp] theorem coordinate_apply (n : ℕ) (z : Space (n + 1)) :
    coordinate n z = (RealLine.point (Cylinder.coordinate n z).1, (Cylinder.coordinate n z).2) := rfl

@[simp] theorem point_apply (n : ℕ) (z : (Space 1 × Space n)) :
    point n z = Cylinder.point n (RealLine.coordinate z.1, z.2) := rfl

theorem coordinate_restrict {n : ℕ} (A : ℝ) (B : Set (Space n)) :
    MeasurePreserving (coordinate n) (volume.restrict (Cylinder.domain A B))
      ((volume.restrict (Interval.domain A)).prod (volume.restrict B)) := by
  have hp := (RealLine.point_restrict (Ioo 0 A)).prod
    (MeasurePreserving.id (volume.restrict B))
  have hc := Cylinder.coordinate_restrict A B
  convert hp.comp hc using 1
  · ext z <;> rfl
  · simp only [Interval.domain]

theorem point_restrict {n : ℕ} (A : ℝ) (B : Set (Space n)) :
    MeasurePreserving (point n)
      ((volume.restrict (Interval.domain A)).prod (volume.restrict B))
      (volume.restrict (Cylinder.domain A B)) := by
  have h := (coordinate n).toHomeomorph.toMeasurableEquiv.measurePreserving_symm
    (volume.restrict (Cylinder.domain A B))
  change MeasurePreserving (point n)
    (Measure.map (coordinate n) (volume.restrict (Cylinder.domain A B))) _ at h
  rwa [(coordinate_restrict A B).map_eq] at h

def productWeight {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B) : Weight (Cylinder.domain A B) where
  density z := WI.density (coordinate n z).1 * WB.density (coordinate n z).2
  measurable := by
    have hprod : AEMeasurable (fun z : Space 1 × Space n => WI.density z.1 * WB.density z.2)
        ((volume.restrict (Interval.domain A)).prod (volume.restrict B)) := by
      exact (WI.measurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Interval.domain A))
          (ν := volume.restrict B))).mul
        (WB.measurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Interval.domain A))
            (ν := volume.restrict B)))
    exact hprod.comp_quasiMeasurePreserving (coordinate_restrict A B).quasiMeasurePreserving
  lower := WI.lower * WB.lower
  upper := WI.upper * WB.upper
  lower_pos := mul_pos WI.lower_pos WB.lower_pos
  lower_bound := by
    have hprod : ∀ᵐ z ∂(volume.restrict (Interval.domain A)).prod (volume.restrict B),
        WI.lower * WB.lower ≤ WI.density z.1 * WB.density z.2 := by
      filter_upwards [
        (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Interval.domain A))
          (ν := volume.restrict B)).ae WI.lower_bound,
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Interval.domain A))
          (ν := volume.restrict B)).ae WB.lower_bound] with z hI hB
      exact mul_le_mul hI hB zero_le (zero_le.trans hI)
    exact (coordinate_restrict A B).quasiMeasurePreserving.ae hprod
  upper_bound := by
    have hprod : ∀ᵐ z ∂(volume.restrict (Interval.domain A)).prod (volume.restrict B),
        WI.density z.1 * WB.density z.2 ≤ WI.upper * WB.upper := by
      filter_upwards [
        (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Interval.domain A))
          (ν := volume.restrict B)).ae WI.upper_bound,
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Interval.domain A))
          (ν := volume.restrict B)).ae WB.upper_bound] with z hI hB
      exact mul_le_mul hI hB zero_le (zero_le.trans hI)
    exact (coordinate_restrict A B).quasiMeasurePreserving.ae hprod

theorem coordinate_weighted {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B) :
    MeasurePreserving (coordinate n) (productWeight WI WB).measure (WI.measure.prod WB.measure) := by
  let μI := volume.restrict (Interval.domain A)
  let μB := volume.restrict B
  have hmI : AEMeasurable (fun x => ((WI.density x : ℝ≥0) : ℝ≥0∞)) μI :=
    WI.measurable.coe_nnreal_ennreal
  have hmB : AEMeasurable (fun y => ((WB.density y : ℝ≥0) : ℝ≥0∞)) μB :=
    WB.measurable.coe_nnreal_ennreal
  have hprod :
      WI.measure.prod WB.measure = (μI.prod μB).withDensity
        (fun z => ((WI.density z.1 : ℝ≥0) : ℝ≥0∞) * ((WB.density z.2 : ℝ≥0) : ℝ≥0∞)) := by
    exact MeasureTheory.prod_withDensity₀ hmI hmB
  have hg : AEMeasurable
      (fun z : Space 1 × Space n => ((WI.density z.1 : ℝ≥0) : ℝ≥0∞) *
        ((WB.density z.2 : ℝ≥0) : ℝ≥0∞)) (μI.prod μB) := by
    exact (hmI.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μI) (ν := μB))).mul
      (hmB.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μI) (ν := μB)))
  have ht := MeasureTransport.withDensity_map₀ (coordinate_restrict A B) hg
  rw [hprod]
  convert ht using 1
  ext z
  simp only [productWeight, BoundedWeight.measure, ENNReal.coe_mul, coordinate_apply]

theorem point_weighted {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B) :
    MeasurePreserving (point n) (WI.measure.prod WB.measure) (productWeight WI WB).measure := by
  have h := (coordinate n).toHomeomorph.toMeasurableEquiv.measurePreserving_symm
    (productWeight WI WB).measure
  change MeasurePreserving (point n)
    (Measure.map (coordinate n) (productWeight WI WB).measure) _ at h
  rwa [(coordinate_weighted WI WB).map_eq] at h

theorem integral_base {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [SFinite WI.measure] [SFinite WB.measure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space (n + 1) → E} (hF : Integrable F (productWeight WI WB).measure) :
    (∫ z, F z ∂(productWeight WI WB).measure) =
      ∫ y, ∫ x, F (point n (x, y)) ∂WI.measure ∂WB.measure := by
  rw [← (point_weighted WI WB).integral_comp
    (point n).toHomeomorph.measurableEmbedding F]
  exact integral_prod_symm _ ((point_weighted WI WB).integrable_comp_of_integrable hF)

theorem integral_fiber {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [SFinite WI.measure] [SFinite WB.measure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space (n + 1) → E} (hF : Integrable F (productWeight WI WB).measure) :
    (∫ z, F z ∂(productWeight WI WB).measure) =
      ∫ x, ∫ y, F (point n (x, y)) ∂WB.measure ∂WI.measure := by
  rw [← (point_weighted WI WB).integral_comp
    (point n).toHomeomorph.measurableEmbedding F]
  exact integral_prod _ ((point_weighted WI WB).integrable_comp_of_integrable hF)

instance productWeight_isProbability {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure] :
    IsProbabilityMeasure (productWeight WI WB).measure := by
  have h := congrArg (fun μ : Measure (Space 1 × Space n) => μ univ)
    (coordinate_weighted WI WB).map_eq
  rw [Measure.map_apply (coordinate n).continuous.measurable MeasurableSet.univ,
    preimage_univ] at h
  refine ⟨h.trans ?_⟩
  exact measure_univ

def l2Equiv {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B) :
    Lp ℝ 2 (WI.measure.prod WB.measure) ≃ₗᵢ[ℝ] Lp ℝ 2 (productWeight WI WB).measure :=
  MeasureTransport.pullbackEquiv (coordinate_weighted WI WB)
    (coordinate n).toHomeomorph.measurableEmbedding

theorem l2Equiv_ae {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    (F : Lp ℝ 2 (WI.measure.prod WB.measure)) :
    l2Equiv WI WB F =ᵐ[(productWeight WI WB).measure] F ∘ coordinate n :=
  MeasureTransport.pullbackEquiv_ae (coordinate_weighted WI WB)
    (coordinate n).toHomeomorph.measurableEmbedding F

end HotSpots.ProductCylinderWeight
