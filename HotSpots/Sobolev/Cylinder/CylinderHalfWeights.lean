import HotSpots.Sobolev.Cylinder.CylinderWeightedReflection
import HotSpots.Sobolev.Cylinder.HalfReflectionTrace
import HotSpots.Sobolev.Cylinder.SlabMeasureSplit
import HotSpots.Sobolev.Compactness.WeightRestriction

/-! Actual restrictions of a symmetric bounded density to the two half cylinders.
Reflection identifies their measures, so the full weighted mass is twice either half. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A)
  (W : WeightedSobolev.Weight (slab (-A) A B))

def positiveWeight : WeightedSobolev.Weight (domain A B) :=
  W.restrictDomain (slab_mono (a := 0) (b := A) (c := -A) (e := A) (by linarith) le_rfl)

def negativeWeight : WeightedSobolev.Weight (slab (-A) 0 B) :=
  W.restrictDomain (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le)

theorem positiveWeight_measure (ho : IsOpen B) :
    (positiveWeight hA W).measure = W.measure.restrict (domain A B) :=
  W.measure_restrictDomain _ (domain_open ho).measurableSet

theorem negativeWeight_measure (ho : IsOpen B) :
    (negativeWeight hA W).measure = W.measure.restrict (slab (-A) 0 B) :=
  W.measure_restrictDomain _ (slab_open ho).measurableSet

theorem weighted_half_measure_split :
    W.measure = (negativeWeight hA W).measure + (positiveWeight hA W).measure := by
  change (volume.restrict (slab (-A) A B)).withDensity (fun z => (W.density z : ℝ≥0∞)) =
    (volume.restrict (slab (-A) 0 B)).withDensity (fun z => (W.density z : ℝ≥0∞)) +
      (volume.restrict (slab 0 A B)).withDensity (fun z => (W.density z : ℝ≥0∞))
  exact (congrArg (fun μ : Measure (Space (n + 1)) =>
    μ.withDensity (fun z => (W.density z : ℝ≥0∞)))
      (slab_measure_split (neg_nonpos.mpr hA.le) hA.le B)).trans
    (withDensity_add_measure _ _ _)

variable (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

include hsym in
theorem weighted_positive_reflection_preserving :
    MeasurePreserving (reflection n) (negativeWeight hA W).measure (positiveWeight hA W).measure := by
  apply (negativeWeight hA W).preserving_of_density (positiveWeight hA W)
    (reflection n).toHomeomorph.measurableEmbedding (reflection_positive_preserving A B)
  have h := ae_restrict_of_ae (s := slab (-A) 0 B) hsym.symm
  rw [Measure.restrict_restrict_of_subset
    (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le)] at h
  exact h

include hsym in
theorem weighted_half_mass :
    (negativeWeight hA W).measure univ = (positiveWeight hA W).measure univ := by
  have h := (weighted_positive_reflection_preserving hA W hsym).map_eq
  have he := congrArg (fun μ : Measure (Space (n + 1)) => μ univ) h
  simpa only [Measure.map_apply (reflection n).continuous.measurable MeasurableSet.univ,
    preimage_univ] using he

include hsym in
theorem weighted_full_mass : W.measure univ = 2 * (positiveWeight hA W).measure univ := by
  have h := congrArg (fun μ : Measure (Space (n + 1)) => μ univ) (weighted_half_measure_split hA W)
  change W.measure univ = (negativeWeight hA W).measure univ + (positiveWeight hA W).measure univ at h
  rw [weighted_half_mass hA W hsym] at h
  exact h.trans (two_mul _).symm

include hsym in
theorem weighted_even_integral {f : Space (n + 1) → ℝ} (ho : IsOpen B)
    (hi : Integrable f W.measure)
    (he : (fun z => f (reflection n z)) =ᵐ[W.measure] f) :
    (∫ z, f z ∂W.measure) = 2 * ∫ z, f z ∂(positiveWeight hA W).measure := by
  have hl : Integrable f (negativeWeight hA W).measure := by
    rw [negativeWeight_measure hA W ho]
    exact hi.restrict
  have hr : Integrable f (positiveWeight hA W).measure := by
    rw [positiveWeight_measure hA W ho]
    exact hi.restrict
  have hel : (fun z => f (reflection n z)) =ᵐ[(negativeWeight hA W).measure] f := by
    rw [negativeWeight_measure hA W ho]
    exact ae_restrict_of_ae he
  have hil : (∫ z, f z ∂(negativeWeight hA W).measure) = ∫ z, f z ∂(positiveWeight hA W).measure :=
    (integral_congr_ae hel.symm).trans
      ((weighted_positive_reflection_preserving hA W hsym).integral_comp
        (reflection n).toHomeomorph.measurableEmbedding f)
  rw [weighted_half_measure_split hA W, integral_add_measure hl hr, hil, two_mul]

include hsym in
theorem weighted_integral_of_half_representatives {F f : Space (n + 1) → ℝ} (ho : IsOpen B)
    (hi : Integrable F W.measure)
    (hl : F =ᵐ[volume.restrict (slab (-A) 0 B)] (fun z => f (reflection n z)))
    (hr : F =ᵐ[volume.restrict (domain A B)] f) :
    (∫ z, F z ∂W.measure) = 2 * ∫ z, f z ∂(positiveWeight hA W).measure := by
  have hil : Integrable F (negativeWeight hA W).measure := by
    rw [negativeWeight_measure hA W ho]
    exact hi.restrict
  have hir : Integrable F (positiveWeight hA W).measure := by
    rw [positiveWeight_measure hA W ho]
    exact hi.restrict
  have hel := integral_congr_ae ((negativeWeight hA W).ae_iff.mpr hl)
  have her := integral_congr_ae ((positiveWeight hA W).ae_iff.mpr hr)
  have hleft := hel.trans ((weighted_positive_reflection_preserving hA W hsym).integral_comp
    (reflection n).toHomeomorph.measurableEmbedding f)
  rw [weighted_half_measure_split hA W, integral_add_measure hil hir, hleft, her, two_mul]

end HotSpots.Cylinder
