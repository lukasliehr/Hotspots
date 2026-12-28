import HotSpots.Core.SpectralGap.VariationalExtensionTransport
import HotSpots.Core.SpectralGap.CylinderParityTestTransport
import HotSpots.Sobolev.Cylinder.CylinderWeightedExtensionPairings
import HotSpots.Core.SpectralGap.CylinderParityFormPairings
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! Both directions of the eigenfunction correspondence on the actual
weighted cylinder forms, including the separately normalized measures.
Every full graph test is supplied by the parity decomposition. -/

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
theorem weightedEvenExtension_eigen_iff {ν : ℝ} (u : graph (positiveWeight hA W)) :
    IsFormEigenfunction W ν ((weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W) u) ↔ IsFormEigenfunction (positiveWeight hA W) ν u := by
  have hs := weightedEvenExtension_form_inner hA ho hb hc hn W hsym
  have he := weightedEvenExtension_form_energy hA ho hb hc hn W hsym
  constructor
  · exact Variational.eigen_restrict_extension (scalarMap (positiveWeight hA W)) (scalarMap W) (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W) 2 (by norm_num) hs he
  · intro hu
    apply Variational.eigen_extend_of_decomposition (scalarMap (positiveWeight hA W)) (scalarMap W) (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W) 2 (by norm_num) hs he
      (weightedEven W hsym) (weightedOdd W hsym) (weightedEven_add_weightedOdd W hsym)
    · exact even_test_is_extension W hsym hA ho hb hc hn (positiveWeight hA W)
    · exact even_extension_odd_test_scalar W hsym hA ho hb hc hn (positiveWeight hA W)
    · intro x v
      rw [variational_energy]
      exact even_extension_odd_test_energy W hsym hA ho hb hc hn (positiveWeight hA W) x v
    · exact hu

include hsym in
theorem weightedOddExtension_eigen_iff {ν : ℝ} (u : mixedSpace hA ho hb hc hn (positiveWeight hA W)) :
    IsFormEigenfunction W ν ((weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W) u) ↔ Variational.IsEigenfunction (mixedInclusion hA ho hb hc hn (positiveWeight hA W)) ν u := by
  have hs := weightedOddExtension_form_inner hA ho hb hc hn W hsym
  have he := weightedOddExtension_form_energy hA ho hb hc hn W hsym
  constructor
  · intro hu
    exact WeakForm.eigen_restrict (mixedInclusion hA ho hb hc hn (positiveWeight hA W)) (scalarMap W) (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W)
      (Variational.energy (mixedInclusion hA ho hb hc hn (positiveWeight hA W))) (Variational.energy (scalarMap W)) 2 (by norm_num) hs he hu
  · intro hu
    apply WeakForm.eigen_extend (mixedInclusion hA ho hb hc hn (positiveWeight hA W)) (scalarMap W) (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W)
      (Variational.energy (mixedInclusion hA ho hb hc hn (positiveWeight hA W))) (Variational.energy (scalarMap W)) 2 (by norm_num) hs he
      (weightedOdd W hsym)
    · exact odd_test_is_extension W hsym hA ho hb hc hn (positiveWeight hA W)
    · intro x v
      apply Variational.scalar_pairing_of_decomposition (scalarMap W) ((weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W) x) ((weightedOdd W hsym) v) ((weightedEven W hsym) v) v
      · exact (add_comm _ _).trans (weightedEven_add_weightedOdd W hsym v)
      · exact odd_extension_even_test_scalar W hsym hA ho hb hc hn (positiveWeight hA W) x v
    · intro x v
      apply Variational.energy_of_decomposition (scalarMap W) ((weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W) x) ((weightedOdd W hsym) v) ((weightedEven W hsym) v) v
      · exact (add_comm _ _).trans (weightedEven_add_weightedOdd W hsym v)
      · exact (variational_energy W _ _).trans
          (odd_extension_even_test_energy W hsym hA ho hb hc hn (positiveWeight hA W) x v)
    · exact hu

variable [IsFiniteMeasure (volume.restrict (slab (-A) A B))]
  [IsFiniteMeasure (volume.restrict (domain A B))]
  (hfull : volume.restrict (slab (-A) A B) ≠ 0)
  (hhalf : volume.restrict (domain A B) ≠ 0)

include hsym in
theorem normalizedEvenExtension_eigen_iff {ν : ℝ} (u : graph ((positiveWeight hA W).normalize hhalf)) :
    IsFormEigenfunction (W.normalize hfull) ν ((weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) u) ↔ IsFormEigenfunction ((positiveWeight hA W).normalize hhalf) ν u := by
  have hs := normalizedEvenExtension_form_inner hA ho hb hc hn W hsym hfull hhalf
  have he := normalizedEvenExtension_form_energy hA ho hb hc hn W hsym hfull hhalf
  constructor
  · exact Variational.eigen_restrict_extension (scalarMap ((positiveWeight hA W).normalize hhalf)) (scalarMap (W.normalize hfull)) (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) 1 (by norm_num) hs he
  · intro hu
    apply Variational.eigen_extend_of_decomposition (scalarMap ((positiveWeight hA W).normalize hhalf)) (scalarMap (W.normalize hfull)) (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) 1 (by norm_num) hs he
      (weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)) (weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)) (weightedEven_add_weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull))
    · exact even_test_is_extension (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)
    · exact even_extension_odd_test_scalar (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)
    · intro x v
      rw [variational_energy]
      exact even_extension_odd_test_energy (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) x v
    · exact hu

include hsym in
theorem normalizedOddExtension_eigen_iff {ν : ℝ} (u : mixedSpace hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) :
    IsFormEigenfunction (W.normalize hfull) ν ((weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) u) ↔ Variational.IsEigenfunction (mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) ν u := by
  have hs := normalizedOddExtension_form_inner hA ho hb hc hn W hsym hfull hhalf
  have he := normalizedOddExtension_form_energy hA ho hb hc hn W hsym hfull hhalf
  constructor
  · intro hu
    exact WeakForm.eigen_restrict (mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) (scalarMap (W.normalize hfull)) (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull))
      (Variational.energy (mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf))) (Variational.energy (scalarMap (W.normalize hfull))) 1 (by norm_num) hs he hu
  · intro hu
    apply WeakForm.eigen_extend (mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) (scalarMap (W.normalize hfull)) (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull))
      (Variational.energy (mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf))) (Variational.energy (scalarMap (W.normalize hfull))) 1 (by norm_num) hs he
      (weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull))
    · exact odd_test_is_extension (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)
    · intro x v
      apply Variational.scalar_pairing_of_decomposition (scalarMap (W.normalize hfull)) ((weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) x) ((weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)) v) ((weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)) v) v
      · exact (add_comm _ _).trans (weightedEven_add_weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) v)
      · exact odd_extension_even_test_scalar (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) x v
    · intro x v
      apply Variational.energy_of_decomposition (scalarMap (W.normalize hfull)) ((weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)) x) ((weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)) v) ((weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)) v) v
      · exact (add_comm _ _).trans (weightedEven_add_weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) v)
      · exact (variational_energy (W.normalize hfull) _ _).trans
          (odd_extension_even_test_energy (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) x v)
    · exact hu

end HotSpots.Cylinder
