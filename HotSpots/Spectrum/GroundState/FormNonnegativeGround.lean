import HotSpots.Spectrum.GroundState.AbsoluteGraphEnergy
import HotSpots.Spectrum.Forms.CylinderMixedSpectrum

/-! A nonnegative lowest eigenfunction for each actual full or mixed form.
This uses absolute-value energy preservation and the global Rayleigh bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

theorem exists_nonnegative_ground {d : ℕ} {K : Set (Space d)} (W : Weight K) (hd : 0 < d)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    ∃ v : graph W, Variational.IsEigenfunction (scalarMap W)
      (Variational.formValue (scalarMap W) (convexSpectrum W hd ho hb hc hn) 0) v ∧
      ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x := by
  let s := convexSpectrum W hd ho hb hc hn
  let u := Variational.formVector (scalarMap W) s 0
  let v := absolute W ho hb hc hn u
  refine ⟨v, ?_, absolute_nonneg W ho hb hc hn u⟩
  apply Variational.eigenfunction_of_equal_energy_norm (scalarMap W) _ u v
    (Variational.formVector_eigen (scalarMap W) s 0)
  · exact Variational.energy_ge_ground (scalarMap W) s (scalarMap_injective W ho)
  · rw [variational_energy W v v, variational_energy W u u]
    exact absolute_energy W ho hb hc hn u
  · exact absolute_scalar_norm_sq W ho hb hc hn u

end HotSpots.WeightedSobolev

namespace HotSpots.Cylinder

open WeightedSobolev

theorem exists_nonnegative_mixed_ground {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B)) :
    ∃ v : mixedSpace hA ho hb hc hn W,
      Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
        (mixedInclusion hA ho hb hc hn W) (mixedValue hA ho hb hc hn W 0) v ∧
      ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x := by
  let u := mixedVector hA ho hb hc hn W 0
  let v := mixedAbsolute hA ho hb hc hn W u
  refine ⟨v, ?_, absolute_nonneg W (domain_open ho) (domain_bounded hb)
    (domain_convex hc) (domain_nonempty hA hn) u.val⟩
  apply Variational.eigenfunction_of_equal_energy_norm (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
    (mixedInclusion hA ho hb hc hn W) _ u v (mixedVector_eigen hA ho hb hc hn W 0)
  · exact Variational.energy_ge_ground (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W) (mixedSpectrum hA ho hb hc hn W) (mixed_inclusion_injective hA ho hb hc hn W)
  · rw [mixed_variational_energy hA ho hb hc hn W v v, mixed_variational_energy hA ho hb hc hn W u u]
    exact absolute_energy W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val
  · exact absolute_scalar_norm_sq W (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) u.val

end HotSpots.Cylinder
