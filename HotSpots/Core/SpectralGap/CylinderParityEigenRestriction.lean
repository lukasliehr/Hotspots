import HotSpots.Core.SpectralGap.CylinderParityEigenfunctions

/-! Restricting an arbitrary full eigenfunction of either parity gives an
eigenfunction of the corresponding actual half form. The odd inverse is
already proved to have zero trace and to equal positive-half restriction. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

theorem extension_inverse_val {E F : Type*}
    (S : Set F) (e : E ≃ S) (T : E → F)
    (he : ∀ x, (e x).val = T x) (u : S) : T (e.symm u) = u.val :=
  (he (e.symm u)).symm.trans (congrArg Subtype.val (e.apply_symm_apply u))

namespace Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

include hsym ho hb hc hn in
theorem weightedEvenRestriction_eigen {ν : ℝ} (u : weightedEvenFullSpace W)
    (hu : IsFormEigenfunction W ν u.val) :
    IsFormEigenfunction (positiveWeight hA W) ν (weightedRestrictPositive hA (positiveWeight hA W) W u.val) := by
  let e := weightedEvenExtensionEquiv W ho hA hb hc hn (positiveWeight hA W)
  have h := extension_inverse_val (weightedEvenFullSpace W) e.toEquiv
    (weightedEvenExtension hA ho hb hc hn (positiveWeight hA W) W)
    (weightedEvenExtensionEquiv_val W ho hA hb hc hn (positiveWeight hA W)) u
  have hv := (weightedEvenExtension_eigen_iff hA ho hb hc hn W hsym (e.symm u)).mp
    ((congrArg (IsFormEigenfunction W ν) h).mpr hu)
  exact (congrArg (IsFormEigenfunction (positiveWeight hA W) ν)
    (weightedEvenExtensionEquiv_symm W ho hA hb hc hn (positiveWeight hA W) u)).mp hv

include hsym ho hb hc hn in
theorem weightedOddRestriction_eigen {ν : ℝ} (u : weightedOddFullSpace W)
    (hu : IsFormEigenfunction W ν u.val) :
    Variational.IsEigenfunction (mixedInclusion hA ho hb hc hn (positiveWeight hA W)) ν
      ((weightedOddExtensionEquiv W ho hA hb hc hn (positiveWeight hA W)).symm u) := by
  let e := weightedOddExtensionEquiv W ho hA hb hc hn (positiveWeight hA W)
  have h := extension_inverse_val (weightedOddFullSpace W) e.toEquiv
    (weightedOddExtension hA ho hb hc hn (positiveWeight hA W) W)
    (weightedOddExtensionEquiv_val W ho hA hb hc hn (positiveWeight hA W)) u
  exact (weightedOddExtension_eigen_iff hA ho hb hc hn W hsym (e.symm u)).mp
    ((congrArg (IsFormEigenfunction W ν) h).mpr hu)

variable [IsFiniteMeasure (volume.restrict (slab (-A) A B))]
  [IsFiniteMeasure (volume.restrict (domain A B))]
  (hfull : volume.restrict (slab (-A) A B) ≠ 0)
  (hhalf : volume.restrict (domain A B) ≠ 0)

include hsym ho hb hc hn in
theorem normalizedEvenRestriction_eigen {ν : ℝ} (u : weightedEvenFullSpace (W.normalize hfull))
    (hu : IsFormEigenfunction (W.normalize hfull) ν u.val) :
    IsFormEigenfunction ((positiveWeight hA W).normalize hhalf) ν
      (weightedRestrictPositive hA ((positiveWeight hA W).normalize hhalf) (W.normalize hfull) u.val) := by
  let e := weightedEvenExtensionEquiv (W.normalize hfull) ho hA hb hc hn ((positiveWeight hA W).normalize hhalf)
  have h := extension_inverse_val (weightedEvenFullSpace (W.normalize hfull)) e.toEquiv
    (weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull))
    (weightedEvenExtensionEquiv_val (W.normalize hfull) ho hA hb hc hn ((positiveWeight hA W).normalize hhalf)) u
  have hv := (normalizedEvenExtension_eigen_iff hA ho hb hc hn W hsym hfull hhalf (e.symm u)).mp
    ((congrArg (IsFormEigenfunction (W.normalize hfull) ν) h).mpr hu)
  exact (congrArg (IsFormEigenfunction ((positiveWeight hA W).normalize hhalf) ν)
    (weightedEvenExtensionEquiv_symm (W.normalize hfull) ho hA hb hc hn ((positiveWeight hA W).normalize hhalf) u)).mp hv

include hsym ho hb hc hn in
theorem normalizedOddRestriction_eigen {ν : ℝ} (u : weightedOddFullSpace (W.normalize hfull))
    (hu : IsFormEigenfunction (W.normalize hfull) ν u.val) :
    Variational.IsEigenfunction (mixedInclusion hA ho hb hc hn ((positiveWeight hA W).normalize hhalf)) ν
      ((weightedOddExtensionEquiv (W.normalize hfull) ho hA hb hc hn ((positiveWeight hA W).normalize hhalf)).symm u) := by
  let e := weightedOddExtensionEquiv (W.normalize hfull) ho hA hb hc hn ((positiveWeight hA W).normalize hhalf)
  have h := extension_inverse_val (weightedOddFullSpace (W.normalize hfull)) e.toEquiv
    (weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull))
    (weightedOddExtensionEquiv_val (W.normalize hfull) ho hA hb hc hn ((positiveWeight hA W).normalize hhalf)) u
  exact (normalizedOddExtension_eigen_iff hA ho hb hc hn W hsym hfull hhalf (e.symm u)).mp
    ((congrArg (IsFormEigenfunction (W.normalize hfull) ν) h).mpr hu)

end Cylinder
end HotSpots
