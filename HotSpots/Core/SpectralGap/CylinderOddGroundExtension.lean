import HotSpots.Core.SpectralGap.CylinderParityEigenfunctions
import HotSpots.Core.SpectralGap.CylinderWeightedExtensionRepresentatives
import HotSpots.Spectrum.GroundState.GroundSimpleApplications

/-! The actual positive mixed ground state extends to a nonzero odd full
Neumann eigenfunction, positive and negative almost everywhere on the
respective halves. No pointwise regularity is asserted. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
  [IsFiniteMeasure (volume.restrict (slab (-A) A B))]
  [IsFiniteMeasure (volume.restrict (domain A B))]
  (hfull : volume.restrict (slab (-A) A B) ≠ 0)
  (hhalf : volume.restrict (domain A B) ≠ 0)

include hsym in
theorem normalized_odd_ground_exists :
    ∃ u : graph (W.normalize hfull),
      IsFormEigenfunction (W.normalize hfull)
        (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) u ∧
      weightedGraphReflection (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u = -u ∧
      (∀ᵐ z ∂volume.restrict (domain A B), 0 < scalarMap (W.normalize hfull) u z) ∧
      (∀ᵐ z ∂volume.restrict (slab (-A) 0 B), scalarMap (W.normalize hfull) u z < 0) := by
  obtain ⟨v, hv, hp, _⟩ := mixed_ground_positive_simple hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)
  let u := weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) v
  refine ⟨u, (normalizedOddExtension_eigen_iff hA ho hb hc hn W hsym hfull hhalf v).mpr hv,
    weightedOddExtension_reflection (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)
      ho hA hb hc hn ((positiveWeight hA W).normalize hhalf) v, ?_, ?_⟩
  · have hr := ((positiveWeight hA W).normalize hhalf).base_absolutelyContinuous.ae_eq
      (weightedOddExtension_scalar_right hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) v)
    have hpos := ((positiveWeight hA W).normalize hhalf).ae_iff.mp hp
    filter_upwards [hr, hpos] with z hz hzp
    exact (congrArg (fun r : ℝ => 0 < r) hz).mpr hzp
  · have hl := (negativeWeight hA W).base_absolutelyContinuous.ae_eq
      (weightedOddExtension_scalar_left hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)
        (W.normalize hfull) (negativeWeight hA W) v)
    have hpos := (reflection_positive_preserving A B).quasiMeasurePreserving.ae
      (((positiveWeight hA W).normalize hhalf).ae_iff.mp hp)
    filter_upwards [hl, hpos] with z hz hzp
    exact (congrArg (fun r : ℝ => r < 0) hz).mpr (neg_neg_of_pos hzp)

end HotSpots.Cylinder
