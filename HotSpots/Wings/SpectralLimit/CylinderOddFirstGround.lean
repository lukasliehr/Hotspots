import HotSpots.Core.SpectralGap.CylinderOddGroundExtension
import HotSpots.Core.SpectralGap.CylinderParityEigenRestriction
import HotSpots.Wings.SpectralLimit.FormOrthogonalEigenpair

/-! An odd first positive full eigenfunction identifies the actual mixed ground and its strict half signs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder
open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

theorem weighted_odd_ground_exists :
    ∃ u : graph W,
      IsFormEigenfunction W (mixedValue hA ho hb hc hn (positiveWeight hA W) 0) u ∧
      weightedGraphReflection W hsym u = -u ∧
      (∀ᵐ z ∂volume.restrict (domain A B), 0 < scalarMap W u z) ∧
      (∀ᵐ z ∂volume.restrict (slab (-A) 0 B), scalarMap W u z < 0) := by
  obtain ⟨v, hv, hp, _⟩ := mixed_ground_positive_simple hA ho hb hc hn (positiveWeight hA W)
  let u := weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W v
  refine ⟨u, (weightedOddExtension_eigen_iff hA ho hb hc hn W hsym v).mpr hv,
    weightedOddExtension_reflection W hsym ho hA hb hc hn (positiveWeight hA W) v, ?_, ?_⟩
  · have hr := (positiveWeight hA W).ae_iff.mp (weightedOddExtension_scalar_right hA ho hb hc hn (positiveWeight hA W) W v)
    filter_upwards [hr, (positiveWeight hA W).ae_iff.mp hp] with z hz hzp
    exact hz ▸ hzp
  · have hl := (negativeWeight hA W).ae_iff.mp (weightedOddExtension_scalar_left hA ho hb hc hn (positiveWeight hA W) W (negativeWeight hA W) v)
    have hpos := (reflection_positive_preserving A B).quasiMeasurePreserving.ae ((positiveWeight hA W).ae_iff.mp hp)
    filter_upwards [hl, hpos] with z hz hzp
    exact hz ▸ (neg_neg_of_pos hzp)

theorem odd_first_ground_exists {lam : ℝ}
    (hfirst : ∀ ν : ℝ, 0 < ν → ∀ f : graph W, IsFormEigenfunction W ν f → lam ≤ ν)
    {F : graph W} (hF : IsFormEigenfunction W lam F) (hodd : weightedGraphReflection W hsym F = -F) :
    mixedValue hA ho hb hc hn (positiveWeight hA W) 0 = lam ∧
    ∃ G : graph W, IsFormEigenfunction W lam G ∧ weightedGraphReflection W hsym G = -G ∧
      (∀ᵐ z ∂volume.restrict (domain A B), 0 < scalarMap W G z) ∧
      (∀ᵐ z ∂volume.restrict (slab (-A) 0 B), scalarMap W G z < 0) := by
  let Fo : weightedOddFullSpace W := ⟨F, (mem_weightedOddFullSpace W hsym ho F).mpr hodd⟩
  have hrestr := weightedOddRestriction_eigen hA ho hb hc hn W hsym Fo hF
  obtain ⟨j, hj⟩ := mixed_eigenvalue_index hA ho hb hc hn (positiveWeight hA W) hrestr
  have hle : mixedValue hA ho hb hc hn (positiveWeight hA W) 0 ≤ lam :=
    (mixedValue_monotone hA ho hb hc hn (positiveWeight hA W) (Nat.zero_le j)).trans_eq hj
  obtain ⟨G, hG, hGo, hp, hm⟩ := weighted_odd_ground_exists hA ho hb hc hn W hsym
  have heq := le_antisymm hle (hfirst _ (mixed_ground_positive hA ho hb hc hn (positiveWeight hA W)) G hG)
  exact ⟨heq, G, heq ▸ hG, hGo, hp, hm⟩

end HotSpots.Cylinder
