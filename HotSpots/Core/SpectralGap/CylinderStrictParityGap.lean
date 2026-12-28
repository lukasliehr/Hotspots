import HotSpots.Core.SpectralGap.CylinderParityRayleigh
import HotSpots.Core.SpectralGap.ParityGapAlgebra
import HotSpots.Core.SpectralGap.WeightedEigenEnergy

/-! A strict half-cylinder variance gap excludes lower positive full
Neumann eigenvalues and forces every eigenfunction at the mixed ground
value into the actual odd space. -/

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
theorem normalized_full_rayleigh_lower (u : graph (W.normalize hfull)) (hu : meanMap (W.normalize hfull) u = 0) :
    mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0 * ‖scalarMap (W.normalize hfull) u‖ ^ 2 ≤
      energy (W.normalize hfull) u u := by
  apply ParityGap.lower_bound
    (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) γ
    (‖scalarMap (W.normalize hfull) (weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)‖ ^ 2)
    (‖scalarMap (W.normalize hfull) (weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)‖ ^ 2)
    _ _ hγ.le (sq_nonneg _)
  · exact weightedParity_scalar_norm_split (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) ho u
  · exact normalized_full_rayleigh_mixture hA ho hb hc hn W hsym hfull hhalf hgap u hu

include hsym hgap hγ in
theorem normalized_positive_eigenvalue_lower {ν : ℝ} (u : graph (W.normalize hfull))
    (hν : 0 < ν) (hu : IsFormEigenfunction (W.normalize hfull) ν u) :
    mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0 ≤ ν := by
  apply ParityGap.eigenvalue_lower _ ν (‖scalarMap (W.normalize hfull) u‖ ^ 2) (energy (W.normalize hfull) u u)
    (form_eigen_scalar_norm_sq_pos (W.normalize hfull) hu)
  · exact normalized_full_rayleigh_lower hA ho hb hc hn W hsym hfull hhalf hgap hγ u
      (form_eigen_mean_zero (W.normalize hfull) hν.ne' hu)
  · exact form_eigen_energy (W.normalize hfull) hu

include hsym hgap hγ in
theorem normalized_ground_even_zero (u : graph (W.normalize hfull))
    (hu : IsFormEigenfunction (W.normalize hfull)
      (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) u) :
    weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u = 0 := by
  have hm := form_eigen_mean_zero (W.normalize hfull)
    (mixed_ground_positive hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)).ne' hu
  have hz := ParityGap.first_component_zero
    (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) γ
    (‖scalarMap (W.normalize hfull) (weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)‖ ^ 2)
    (‖scalarMap (W.normalize hfull) (weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)‖ ^ 2)
    (‖scalarMap (W.normalize hfull) u‖ ^ 2) (energy (W.normalize hfull) u u) hγ (sq_nonneg _)
    (weightedParity_scalar_norm_split (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) ho u)
    (normalized_full_rayleigh_mixture hA ho hb hc hn W hsym hfull hhalf hgap u hm)
    (form_eigen_energy (W.normalize hfull) hu)
  apply scalarMap_injective (W.normalize hfull) (slab_open ho)
  exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hz)).trans ((scalarMap (W.normalize hfull)).map_zero).symm

include hsym hgap hγ in
theorem normalized_ground_odd (u : graph (W.normalize hfull))
    (hu : IsFormEigenfunction (W.normalize hfull)
      (mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0) u) :
    weightedGraphReflection (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u = -u := by
  have hEven := normalized_ground_even_zero hA ho hb hc hn W hsym hfull hhalf hgap hγ u hu
  have hOdd : weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u = u := by
    have h := weightedEven_add_weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u
    rw [hEven, zero_add] at h
    exact h
  calc
    _ = weightedGraphReflection (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)
        (weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u) :=
      congrArg (weightedGraphReflection (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)) hOdd.symm
    _ = -weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u :=
      weightedOdd_reflection (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) ho u
    _ = -u := congrArg Neg.neg hOdd

end HotSpots.Cylinder
