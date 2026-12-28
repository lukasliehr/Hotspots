import HotSpots.Sobolev.Cylinder.CylinderWeightedExtensions
import HotSpots.Sobolev.Cylinder.CylinderExtensionPairingRepresentatives
import HotSpots.Sobolev.Cylinder.CylinderWeightNormalization
import HotSpots.Sobolev.Cylinder.WeightedPairingTransfer

/-! Exact scalar and energy pairings for the actual weighted extensions.
Unnormalized pairings double; probability-normalized pairings agree exactly. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

include hsym in
theorem weightedEvenExtension_scalar_inner (u v : graph (positiveWeight hA W)) :
    inner ℝ (scalarMap W (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W u))
      (scalarMap W (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W v)) =
      2 * inner ℝ (scalarMap (positiveWeight hA W) u) (scalarMap (positiveWeight hA W) v) := by
  let u₀ := toBaseGraph (positiveWeight hA W) u
  let v₀ := toBaseGraph (positiveWeight hA W) v
  calc
    _ = ∫ z, inner ℝ (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn u₀) z)
        (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn v₀) z) ∂W.measure :=
      scalar_inner_fromBase W (evenExtension hA ho hb hc hn u₀) (evenExtension hA ho hb hc hn v₀)
    _ = 2 * ∫ z, inner ℝ (Sobolev.scalarMap _ u₀ z) (Sobolev.scalarMap _ v₀ z) ∂(positiveWeight hA W).measure := by
      apply weighted_integral_of_half_representatives hA W hsym ho
      · exact W.integrable_inner_base (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn u₀))
          (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn v₀))
      · exact evenExtension_scalar_pair_left hA ho hb hc hn u₀ v₀
      · exact evenExtension_scalar_pair_right hA ho hb hc hn u₀ v₀
    _ = 2 * inner ℝ (scalarMap (positiveWeight hA W) u) (scalarMap (positiveWeight hA W) v) :=
      congrArg (fun r : ℝ => 2 * r) (scalar_inner_toBase (positiveWeight hA W) u v)

include hsym in
theorem weightedEvenExtension_energy (u v : graph (positiveWeight hA W)) :
    energy W (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W u) (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W v) =
      2 * energy (positiveWeight hA W) u v := by
  let u₀ := toBaseGraph (positiveWeight hA W) u
  let v₀ := toBaseGraph (positiveWeight hA W) v
  calc
    _ = ∫ z, inner ℝ (Sobolev.gradientMap _ (evenExtension hA ho hb hc hn u₀) z)
        (Sobolev.gradientMap _ (evenExtension hA ho hb hc hn v₀) z) ∂W.measure :=
      energy_fromBase W (evenExtension hA ho hb hc hn u₀) (evenExtension hA ho hb hc hn v₀)
    _ = 2 * ∫ z, inner ℝ (Sobolev.gradientMap _ u₀ z) (Sobolev.gradientMap _ v₀ z) ∂(positiveWeight hA W).measure := by
      apply weighted_integral_of_half_representatives hA W hsym ho
      · exact W.integrable_inner_base (Sobolev.gradientMap _ (evenExtension hA ho hb hc hn u₀))
          (Sobolev.gradientMap _ (evenExtension hA ho hb hc hn v₀))
      · exact evenExtension_gradient_pair_left hA ho hb hc hn u₀ v₀
      · exact evenExtension_gradient_pair_right hA ho hb hc hn u₀ v₀
    _ = 2 * energy (positiveWeight hA W) u v :=
      congrArg (fun r : ℝ => 2 * r) (energy_toBase (positiveWeight hA W) u v)

include hsym in
theorem weightedOddExtension_scalar_inner (u v : mixedSpace hA ho hb hc hn (positiveWeight hA W)) :
    inner ℝ (scalarMap W (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W u))
      (scalarMap W (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W v)) =
      2 * inner ℝ (scalarMap (positiveWeight hA W) u.val) (scalarMap (positiveWeight hA W) v.val) := by
  let u₀ := mixedToBase hA ho hb hc hn (positiveWeight hA W) u
  let v₀ := mixedToBase hA ho hb hc hn (positiveWeight hA W) v
  calc
    _ = ∫ z, inner ℝ (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn u₀) z)
        (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn v₀) z) ∂W.measure :=
      scalar_inner_fromBase W (oddExtension hA ho hb hc hn u₀) (oddExtension hA ho hb hc hn v₀)
    _ = 2 * ∫ z, inner ℝ (Sobolev.scalarMap _ u₀.val z) (Sobolev.scalarMap _ v₀.val z) ∂(positiveWeight hA W).measure := by
      apply weighted_integral_of_half_representatives hA W hsym ho
      · exact W.integrable_inner_base (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn u₀))
          (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn v₀))
      · exact oddExtension_scalar_pair_left hA ho hb hc hn u₀ v₀
      · exact oddExtension_scalar_pair_right hA ho hb hc hn u₀ v₀
    _ = 2 * inner ℝ (scalarMap (positiveWeight hA W) u.val) (scalarMap (positiveWeight hA W) v.val) :=
      congrArg (fun r : ℝ => 2 * r) (scalar_inner_toBase (positiveWeight hA W) u.val v.val)

include hsym in
theorem weightedOddExtension_energy (u v : mixedSpace hA ho hb hc hn (positiveWeight hA W)) :
    energy W (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W u) (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W v) =
      2 * energy (positiveWeight hA W) u.val v.val := by
  let u₀ := mixedToBase hA ho hb hc hn (positiveWeight hA W) u
  let v₀ := mixedToBase hA ho hb hc hn (positiveWeight hA W) v
  calc
    _ = ∫ z, inner ℝ (Sobolev.gradientMap _ (oddExtension hA ho hb hc hn u₀) z)
        (Sobolev.gradientMap _ (oddExtension hA ho hb hc hn v₀) z) ∂W.measure :=
      energy_fromBase W (oddExtension hA ho hb hc hn u₀) (oddExtension hA ho hb hc hn v₀)
    _ = 2 * ∫ z, inner ℝ (Sobolev.gradientMap _ u₀.val z) (Sobolev.gradientMap _ v₀.val z) ∂(positiveWeight hA W).measure := by
      apply weighted_integral_of_half_representatives hA W hsym ho
      · exact W.integrable_inner_base (Sobolev.gradientMap _ (oddExtension hA ho hb hc hn u₀))
          (Sobolev.gradientMap _ (oddExtension hA ho hb hc hn v₀))
      · exact oddExtension_gradient_pair_left hA ho hb hc hn u₀ v₀
      · exact oddExtension_gradient_pair_right hA ho hb hc hn u₀ v₀
    _ = 2 * energy (positiveWeight hA W) u.val v.val :=
      congrArg (fun r : ℝ => 2 * r) (energy_toBase (positiveWeight hA W) u.val v.val)

include hsym in
theorem weightedEvenExtension_scalar_norm_sq (u : graph (positiveWeight hA W)) :
    ‖scalarMap W (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W u)‖ ^ 2 =
      2 * ‖scalarMap (positiveWeight hA W) u‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using weightedEvenExtension_scalar_inner hA ho hb hc hn W hsym u u

include hsym in
theorem weightedEvenExtension_graph_norm_sq (u : graph (positiveWeight hA W)) :
    ‖weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  have h := graph_pairing_of_components W (positiveWeight hA W) 2
    (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W u)
    (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W u) u u
    (weightedEvenExtension_scalar_inner hA ho hb hc hn W hsym u u)
    (weightedEvenExtension_energy hA ho hb hc hn W hsym u u)
  simp only [real_inner_self_eq_norm_sq] at h
  exact h

include hsym in
theorem weightedOddExtension_scalar_norm_sq (u : mixedSpace hA ho hb hc hn (positiveWeight hA W)) :
    ‖scalarMap W (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W u)‖ ^ 2 =
      2 * ‖scalarMap (positiveWeight hA W) u.val‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using weightedOddExtension_scalar_inner hA ho hb hc hn W hsym u u

include hsym in
theorem weightedOddExtension_graph_norm_sq (u : mixedSpace hA ho hb hc hn (positiveWeight hA W)) :
    ‖weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  have h := graph_pairing_of_components W (positiveWeight hA W) 2
    (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W u)
    (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W u) u.val u.val
    (weightedOddExtension_scalar_inner hA ho hb hc hn W hsym u u)
    (weightedOddExtension_energy hA ho hb hc hn W hsym u u)
  simp only [real_inner_self_eq_norm_sq] at h
  exact h

variable [IsFiniteMeasure (volume.restrict (slab (-A) A B))]
  [IsFiniteMeasure (volume.restrict (domain A B))]
  (hfull : volume.restrict (slab (-A) A B) ≠ 0)
  (hhalf : volume.restrict (domain A B) ≠ 0)

include hsym in
theorem normalizedEvenExtension_scalar_inner (u v : graph ((positiveWeight hA W).normalize hhalf)) :
    inner ℝ (scalarMap (W.normalize hfull) (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u))
      (scalarMap (W.normalize hfull) (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) v)) =
      inner ℝ (scalarMap ((positiveWeight hA W).normalize hhalf) u) (scalarMap ((positiveWeight hA W).normalize hhalf) v) := by
  let u₀ := toBaseGraph ((positiveWeight hA W).normalize hhalf) u
  let v₀ := toBaseGraph ((positiveWeight hA W).normalize hhalf) v
  calc
    _ = ∫ z, inner ℝ (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn u₀) z)
        (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn v₀) z) ∂(W.normalize hfull).measure :=
      scalar_inner_fromBase (W.normalize hfull) (evenExtension hA ho hb hc hn u₀) (evenExtension hA ho hb hc hn v₀)
    _ = ∫ z, inner ℝ (Sobolev.scalarMap _ u₀ z) (Sobolev.scalarMap _ v₀ z) ∂((positiveWeight hA W).normalize hhalf).measure := by
      apply normalized_integral_of_half_representatives hA W hsym hfull hhalf ho
      · exact W.integrable_inner_base (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn u₀))
          (Sobolev.scalarMap _ (evenExtension hA ho hb hc hn v₀))
      · exact evenExtension_scalar_pair_left hA ho hb hc hn u₀ v₀
      · exact evenExtension_scalar_pair_right hA ho hb hc hn u₀ v₀
    _ = inner ℝ (scalarMap ((positiveWeight hA W).normalize hhalf) u) (scalarMap ((positiveWeight hA W).normalize hhalf) v) :=
      scalar_inner_toBase ((positiveWeight hA W).normalize hhalf) u v

include hsym in
theorem normalizedEvenExtension_energy (u v : graph ((positiveWeight hA W).normalize hhalf)) :
    energy (W.normalize hfull) (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u) (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) v) =
      energy ((positiveWeight hA W).normalize hhalf) u v := by
  let u₀ := toBaseGraph ((positiveWeight hA W).normalize hhalf) u
  let v₀ := toBaseGraph ((positiveWeight hA W).normalize hhalf) v
  calc
    _ = ∫ z, inner ℝ (Sobolev.gradientMap _ (evenExtension hA ho hb hc hn u₀) z)
        (Sobolev.gradientMap _ (evenExtension hA ho hb hc hn v₀) z) ∂(W.normalize hfull).measure :=
      energy_fromBase (W.normalize hfull) (evenExtension hA ho hb hc hn u₀) (evenExtension hA ho hb hc hn v₀)
    _ = ∫ z, inner ℝ (Sobolev.gradientMap _ u₀ z) (Sobolev.gradientMap _ v₀ z) ∂((positiveWeight hA W).normalize hhalf).measure := by
      apply normalized_integral_of_half_representatives hA W hsym hfull hhalf ho
      · exact W.integrable_inner_base (Sobolev.gradientMap _ (evenExtension hA ho hb hc hn u₀))
          (Sobolev.gradientMap _ (evenExtension hA ho hb hc hn v₀))
      · exact evenExtension_gradient_pair_left hA ho hb hc hn u₀ v₀
      · exact evenExtension_gradient_pair_right hA ho hb hc hn u₀ v₀
    _ = energy ((positiveWeight hA W).normalize hhalf) u v :=
      energy_toBase ((positiveWeight hA W).normalize hhalf) u v

include hsym in
theorem normalizedOddExtension_scalar_inner (u v : mixedSpace hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) :
    inner ℝ (scalarMap (W.normalize hfull) (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u))
      (scalarMap (W.normalize hfull) (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) v)) =
      inner ℝ (scalarMap ((positiveWeight hA W).normalize hhalf) u.val) (scalarMap ((positiveWeight hA W).normalize hhalf) v.val) := by
  let u₀ := mixedToBase hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) u
  let v₀ := mixedToBase hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) v
  calc
    _ = ∫ z, inner ℝ (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn u₀) z)
        (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn v₀) z) ∂(W.normalize hfull).measure :=
      scalar_inner_fromBase (W.normalize hfull) (oddExtension hA ho hb hc hn u₀) (oddExtension hA ho hb hc hn v₀)
    _ = ∫ z, inner ℝ (Sobolev.scalarMap _ u₀.val z) (Sobolev.scalarMap _ v₀.val z) ∂((positiveWeight hA W).normalize hhalf).measure := by
      apply normalized_integral_of_half_representatives hA W hsym hfull hhalf ho
      · exact W.integrable_inner_base (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn u₀))
          (Sobolev.scalarMap _ (oddExtension hA ho hb hc hn v₀))
      · exact oddExtension_scalar_pair_left hA ho hb hc hn u₀ v₀
      · exact oddExtension_scalar_pair_right hA ho hb hc hn u₀ v₀
    _ = inner ℝ (scalarMap ((positiveWeight hA W).normalize hhalf) u.val) (scalarMap ((positiveWeight hA W).normalize hhalf) v.val) :=
      scalar_inner_toBase ((positiveWeight hA W).normalize hhalf) u.val v.val

include hsym in
theorem normalizedOddExtension_energy (u v : mixedSpace hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) :
    energy (W.normalize hfull) (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u) (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) v) =
      energy ((positiveWeight hA W).normalize hhalf) u.val v.val := by
  let u₀ := mixedToBase hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) u
  let v₀ := mixedToBase hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) v
  calc
    _ = ∫ z, inner ℝ (Sobolev.gradientMap _ (oddExtension hA ho hb hc hn u₀) z)
        (Sobolev.gradientMap _ (oddExtension hA ho hb hc hn v₀) z) ∂(W.normalize hfull).measure :=
      energy_fromBase (W.normalize hfull) (oddExtension hA ho hb hc hn u₀) (oddExtension hA ho hb hc hn v₀)
    _ = ∫ z, inner ℝ (Sobolev.gradientMap _ u₀.val z) (Sobolev.gradientMap _ v₀.val z) ∂((positiveWeight hA W).normalize hhalf).measure := by
      apply normalized_integral_of_half_representatives hA W hsym hfull hhalf ho
      · exact W.integrable_inner_base (Sobolev.gradientMap _ (oddExtension hA ho hb hc hn u₀))
          (Sobolev.gradientMap _ (oddExtension hA ho hb hc hn v₀))
      · exact oddExtension_gradient_pair_left hA ho hb hc hn u₀ v₀
      · exact oddExtension_gradient_pair_right hA ho hb hc hn u₀ v₀
    _ = energy ((positiveWeight hA W).normalize hhalf) u.val v.val :=
      energy_toBase ((positiveWeight hA W).normalize hhalf) u.val v.val

include hsym in
theorem normalizedEvenExtension_scalar_norm_sq (u : graph ((positiveWeight hA W).normalize hhalf)) :
    ‖scalarMap (W.normalize hfull)
      (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u)‖ ^ 2 =
        ‖scalarMap ((positiveWeight hA W).normalize hhalf) u‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    normalizedEvenExtension_scalar_inner hA ho hb hc hn W hsym hfull hhalf u u

include hsym in
theorem normalizedOddExtension_scalar_norm_sq (u : mixedSpace hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) :
    ‖scalarMap (W.normalize hfull)
      (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u)‖ ^ 2 =
        ‖scalarMap ((positiveWeight hA W).normalize hhalf) u.val‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    normalizedOddExtension_scalar_inner hA ho hb hc hn W hsym hfull hhalf u u

end HotSpots.Cylinder
