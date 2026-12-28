import HotSpots.Core.SpectralGap.CylinderOddGroundExtension
import HotSpots.Core.SpectralGap.CylinderParityEigenRestriction

/-! The odd portion of the full eigenspace at the mixed ground value is
simple, using the actual inverse restriction and mixed ground simplicity. -/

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
theorem normalized_odd_ground_restrictions_proportional
    (u v : weightedOddFullSpace (W.normalize hfull))
    (hu : IsFormEigenfunction (W.normalize hfull)
      (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) u.val)
    (hv : IsFormEigenfunction (W.normalize hfull)
      (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) v.val) :
    ∃ c : ℝ,
      (weightedOddExtensionEquiv (W.normalize hfull) ho hA hb hc hn ((positiveWeight hA W).normalize hhalf)).symm v =
        c • (weightedOddExtensionEquiv (W.normalize hfull) ho hA hb hc hn ((positiveWeight hA W).normalize hhalf)).symm u := by
  exact mixed_ground_proportional hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) _ _
    (normalizedOddRestriction_eigen hA ho hb hc hn W hsym hfull hhalf u hu)
    (normalizedOddRestriction_eigen hA ho hb hc hn W hsym hfull hhalf v hv)

include hsym in
theorem normalized_odd_ground_proportional (u v : weightedOddFullSpace (W.normalize hfull))
    (hu : IsFormEigenfunction (W.normalize hfull)
      (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) u.val)
    (hv : IsFormEigenfunction (W.normalize hfull)
      (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) v.val) :
    ∃ c : ℝ, v.val = c • u.val := by
  let e := weightedOddExtensionEquiv (W.normalize hfull) ho hA hb hc hn ((positiveWeight hA W).normalize hhalf)
  obtain ⟨c, hc'⟩ := normalized_odd_ground_restrictions_proportional hA ho hb hc hn W hsym hfull hhalf u v hu hv
  have heq : v = c • u := e.symm.injective (hc'.trans (e.symm.map_smul c u).symm)
  exact ⟨c, congrArg Subtype.val heq⟩

end HotSpots.Cylinder
