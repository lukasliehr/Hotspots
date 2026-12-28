import HotSpots.Sobolev.Cylinder.WeightTransport
import HotSpots.Sobolev.Cylinder.WeightedOrthogonal
import HotSpots.Sobolev.Cylinder.CylinderGraphReflection

/-! Reflection of the actual weighted graph, constructed from the
almost-everywhere symmetry of the bounded density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (W : WeightedSobolev.Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

include hsym in
theorem weighted_reflection_preserving : MeasurePreserving (reflection n) W.measure W.measure :=
  W.preserving_of_density W (reflection n).toHomeomorph.measurableEmbedding
    (reflection_preserving A B) hsym.symm

def weightedGraphReflection : WeightedSobolev.graph W →ₗᵢ[ℝ] WeightedSobolev.graph W :=
  WeightedSobolev.orthogonal (reflection n) W W (reflection_symmetric_slab A B)
    (weighted_reflection_preserving W hsym)

theorem weightedGraphReflection_scalar (u : WeightedSobolev.graph W) :
    WeightedSobolev.scalarMap W (weightedGraphReflection W hsym u) =ᵐ[W.measure]
      (fun z => WeightedSobolev.scalarMap W u (reflection n z)) :=
  WeightedSobolev.orthogonal_scalar (reflection n) W W (reflection_symmetric_slab A B)
    (weighted_reflection_preserving W hsym) u

theorem weightedGraphReflection_gradient (u : WeightedSobolev.graph W) :
    WeightedSobolev.gradientMap W (weightedGraphReflection W hsym u) =ᵐ[W.measure]
      (fun z => reflection n (WeightedSobolev.gradientMap W u (reflection n z))) := by
  simpa only [reflection_symm, weightedGraphReflection] using
    WeightedSobolev.orthogonal_gradient (reflection n) W W (reflection_symmetric_slab A B)
      (weighted_reflection_preserving W hsym) u

theorem weightedGraphReflection_involutive (ho : IsOpen B) (u : WeightedSobolev.graph W) :
    weightedGraphReflection W hsym (weightedGraphReflection W hsym u) = u := by
  apply WeightedSobolev.scalarMap_injective W (slab_open ho)
  apply Lp.ext
  exact InvolutivePullback.twice_ae (weighted_reflection_preserving W hsym) (reflection_involutive n)
    id (fun _ => rfl) (weightedGraphReflection_scalar W hsym u)
    (weightedGraphReflection_scalar W hsym (weightedGraphReflection W hsym u))

theorem weightedGraphReflection_energy (u v : WeightedSobolev.graph W) :
    WeightedSobolev.energy W (weightedGraphReflection W hsym u) (weightedGraphReflection W hsym v) =
      WeightedSobolev.energy W u v :=
  WeightedSobolev.orthogonal_energy (reflection n) W W (reflection_symmetric_slab A B)
    (weighted_reflection_preserving W hsym) u v

theorem weightedGraphReflection_scalar_inner (u v : WeightedSobolev.graph W) :
    inner ℝ (WeightedSobolev.scalarMap W (weightedGraphReflection W hsym u))
      (WeightedSobolev.scalarMap W (weightedGraphReflection W hsym v)) =
      inner ℝ (WeightedSobolev.scalarMap W u) (WeightedSobolev.scalarMap W v) :=
  WeightedSobolev.orthogonal_scalar_inner (reflection n) W W (reflection_symmetric_slab A B)
    (weighted_reflection_preserving W hsym) u v

end HotSpots.Cylinder
