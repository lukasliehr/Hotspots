import HotSpots.Foundations.CylinderWeightedExtensionPairings
import HotSpots.Foundations.CylinderWeightedParityEquivalences

/-! Actual isometric equivalences for the separately normalized full and
half cylinder measures. The odd source is the existing mixed form space. -/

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
theorem normalizedEvenExtension_norm (u : graph ((positiveWeight hA W).normalize hhalf)) :
    ‖weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := graph_pairing_of_components (W.normalize hfull) ((positiveWeight hA W).normalize hhalf) 1
    (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u)
    (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u) u u
    (by simpa only [one_mul] using normalizedEvenExtension_scalar_inner hA ho hb hc hn W hsym hfull hhalf u u)
    (by simpa only [one_mul] using normalizedEvenExtension_energy hA ho hb hc hn W hsym hfull hhalf u u)
  simp only [real_inner_self_eq_norm_sq, one_mul] at h
  exact h

include hsym in
theorem normalizedOddExtension_norm (u : mixedSpace hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) :
    ‖weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := graph_pairing_of_components (W.normalize hfull) ((positiveWeight hA W).normalize hhalf) 1
    (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u)
    (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u) u.val u.val
    (by simpa only [one_mul] using normalizedOddExtension_scalar_inner hA ho hb hc hn W hsym hfull hhalf u u)
    (by simpa only [one_mul] using normalizedOddExtension_energy hA ho hb hc hn W hsym hfull hhalf u u)
  simp only [real_inner_self_eq_norm_sq, one_mul] at h
  exact h

def normalizedEvenExtensionIsometry :
    graph ((positiveWeight hA W).normalize hhalf) ≃ₗᵢ[ℝ] weightedEvenFullSpace (W.normalize hfull) where
  toLinearEquiv := (weightedEvenExtensionEquiv (W.normalize hfull) ho hA hb hc hn
    ((positiveWeight hA W).normalize hhalf)).toLinearEquiv
  norm_map' u := normalizedEvenExtension_norm hA ho hb hc hn W hsym hfull hhalf u

def normalizedOddExtensionIsometry :
    mixedSpace hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) ≃ₗᵢ[ℝ] weightedOddFullSpace (W.normalize hfull) where
  toLinearEquiv := (weightedOddExtensionEquiv (W.normalize hfull) ho hA hb hc hn
    ((positiveWeight hA W).normalize hhalf)).toLinearEquiv
  norm_map' u := normalizedOddExtension_norm hA ho hb hc hn W hsym hfull hhalf u

end HotSpots.Cylinder
