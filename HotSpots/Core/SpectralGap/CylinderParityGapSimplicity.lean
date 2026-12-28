import HotSpots.Core.SpectralGap.CylinderStrictParityGap
import HotSpots.Core.SpectralGap.CylinderOddGroundSimplicity
import HotSpots.Core.SpectralGap.CylinderParityEigenRestriction

/-! The strict half variance gap makes the full mixed-ground eigenspace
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
  {γ : ℝ}
  (hgap : ∀ v : graph ((positiveWeight hA W).normalize hhalf),
    γ * ‖FiniteMean.center ((positiveWeight hA W).normalize hhalf).measure
      (scalarMap ((positiveWeight hA W).normalize hhalf) v)‖ ^ 2 ≤ energy ((positiveWeight hA W).normalize hhalf) v v)
  (hγ : mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0 < γ)

include hsym hgap hγ in
theorem normalized_ground_proportional (u v : graph (W.normalize hfull))
    (hu : IsFormEigenfunction (W.normalize hfull)
      (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) u)
    (hv : IsFormEigenfunction (W.normalize hfull)
      (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) v) :
    ∃ c : ℝ, v = c • u := by
  let zu : weightedOddFullSpace (W.normalize hfull) := ⟨u,
    (mem_weightedOddFullSpace (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) ho u).mpr
      (normalized_ground_odd hA ho hb hc hn W hsym hfull hhalf hgap hγ u hu)⟩
  let zv : weightedOddFullSpace (W.normalize hfull) := ⟨v,
    (mem_weightedOddFullSpace (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) ho v).mpr
      (normalized_ground_odd hA ho hb hc hn W hsym hfull hhalf hgap hγ v hv)⟩
  exact normalized_odd_ground_proportional hA ho hb hc hn W hsym hfull hhalf zu zv hu hv

include hsym hgap hγ in
theorem normalized_ground_finrank :
    Module.finrank ℝ (Variational.formEigenspace (scalarMap (W.normalize hfull))
      (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0)) = 1 := by
  apply Variational.formEigenspace_finrank_eq_one (scalarMap (W.normalize hfull))
    (scalarMap_injective (W.normalize hfull) (slab_open ho))
    (scalarMap_isCompactOperator (W.normalize hfull) (slab_open ho) (slab_bounded hb) (slab_convex hc)) _
    (normalized_ground_proportional hA ho hb hc hn W hsym hfull hhalf hgap hγ)
  obtain ⟨u, hu, _⟩ := normalized_odd_ground_exists hA ho hb hc hn W hsym hfull hhalf
  exact ⟨u, hu⟩

end HotSpots.Cylinder
