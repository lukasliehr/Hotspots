import HotSpots.Sobolev.Cylinder.CylinderWeightedReflection
import HotSpots.Sobolev.Cylinder.OrthogonalInvolution

/-! The actual weighted cylinder graph splits into even and odd parts,
with orthogonality in scalar L2 and gradient energy separately. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Cylinder

open MeasureTheory Set Filter

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (W : WeightedSobolev.Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
  (ho : IsOpen B)

def weightedEven : WeightedSobolev.graph W →L[ℝ] WeightedSobolev.graph W :=
  Involution.even (weightedGraphReflection W hsym).toContinuousLinearMap

def weightedOdd : WeightedSobolev.graph W →L[ℝ] WeightedSobolev.graph W :=
  Involution.odd (weightedGraphReflection W hsym).toContinuousLinearMap

theorem weightedEven_add_weightedOdd (u : WeightedSobolev.graph W) :
    weightedEven W hsym u + weightedOdd W hsym u = u :=
  Involution.even_add_odd (weightedGraphReflection W hsym).toContinuousLinearMap u

include ho in
theorem weightedEven_reflection (u : WeightedSobolev.graph W) :
    weightedGraphReflection W hsym (weightedEven W hsym u) = weightedEven W hsym u :=
  Involution.reflect_even (weightedGraphReflection W hsym).toContinuousLinearMap
    (weightedGraphReflection_involutive W hsym ho) u

include ho in
theorem weightedOdd_reflection (u : WeightedSobolev.graph W) :
    weightedGraphReflection W hsym (weightedOdd W hsym u) = - weightedOdd W hsym u :=
  Involution.reflect_odd (weightedGraphReflection W hsym).toContinuousLinearMap
    (weightedGraphReflection_involutive W hsym ho) u

include ho in
theorem weightedEven_idempotent (u : WeightedSobolev.graph W) :
    weightedEven W hsym (weightedEven W hsym u) = weightedEven W hsym u :=
  Involution.even_idempotent (weightedGraphReflection W hsym).toContinuousLinearMap
    (weightedGraphReflection_involutive W hsym ho) u

include ho in
theorem weightedOdd_idempotent (u : WeightedSobolev.graph W) :
    weightedOdd W hsym (weightedOdd W hsym u) = weightedOdd W hsym u :=
  Involution.odd_idempotent (weightedGraphReflection W hsym).toContinuousLinearMap
    (weightedGraphReflection_involutive W hsym ho) u

include ho in
theorem weightedEven_odd_inner (u v : WeightedSobolev.graph W) :
    inner ℝ (WeightedSobolev.scalarMap W (weightedEven W hsym u))
      (WeightedSobolev.scalarMap W (weightedOdd W hsym v)) = 0 :=
  by
    refine Involution.even_odd_pairing (weightedGraphReflection W hsym).toContinuousLinearMap ?_
      (WeightedSobolev.scalarMap W) ?_ u v
    · exact weightedGraphReflection_involutive W hsym ho
    · exact weightedGraphReflection_scalar_inner W hsym

include ho in
theorem weightedEven_odd_energy (u v : WeightedSobolev.graph W) :
    WeightedSobolev.energy W (weightedEven W hsym u) (weightedOdd W hsym v) = 0 :=
  by
    refine Involution.even_odd_pairing (weightedGraphReflection W hsym).toContinuousLinearMap ?_
      (WeightedSobolev.gradientMap W) ?_ u v
    · exact weightedGraphReflection_involutive W hsym ho
    · exact weightedGraphReflection_energy W hsym

include ho in
theorem weightedParity_scalar_norm_split (u : WeightedSobolev.graph W) :
    ‖WeightedSobolev.scalarMap W u‖ ^ 2 =
      ‖WeightedSobolev.scalarMap W (weightedEven W hsym u)‖ ^ 2 +
      ‖WeightedSobolev.scalarMap W (weightedOdd W hsym u)‖ ^ 2 :=
  by
    refine Involution.squared_norm_split (weightedGraphReflection W hsym).toContinuousLinearMap ?_
      (WeightedSobolev.scalarMap W) ?_ u
    · exact weightedGraphReflection_involutive W hsym ho
    · exact weightedGraphReflection_scalar_inner W hsym

include ho in
theorem weightedParity_energy_split (u : WeightedSobolev.graph W) :
    WeightedSobolev.energy W u u =
      WeightedSobolev.energy W (weightedEven W hsym u) (weightedEven W hsym u) +
      WeightedSobolev.energy W (weightedOdd W hsym u) (weightedOdd W hsym u) := by
  simp only [WeightedSobolev.energy, real_inner_self_eq_norm_sq]
  refine Involution.squared_norm_split (weightedGraphReflection W hsym).toContinuousLinearMap ?_
    (WeightedSobolev.gradientMap W) ?_ u
  · exact weightedGraphReflection_involutive W hsym ho
  · exact weightedGraphReflection_energy W hsym

end HotSpots.Cylinder
