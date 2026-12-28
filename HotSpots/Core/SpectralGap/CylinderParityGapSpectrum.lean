import HotSpots.Core.SpectralGap.CylinderParityGapSimplicity
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum

/-! Identification with index one of the constructed full Neumann
spectrum, under the stated strict half variance gap. -/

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
theorem normalized_full_first_value_eq :
    Variational.formValue (scalarMap (W.normalize hfull))
      (convexSpectrum (W.normalize hfull) (Nat.succ_pos n) (slab_open ho) (slab_bounded hb) (slab_convex hc)
        (slab_nonempty (lt_trans (neg_lt_zero.mpr hA) hA) hn)) 1 =
          mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0 := by
  let s := convexSpectrum (W.normalize hfull) (Nat.succ_pos n) (slab_open ho) (slab_bounded hb) (slab_convex hc)
    (slab_nonempty (lt_trans (neg_lt_zero.mpr hA) hA) hn)
  apply le_antisymm
  · obtain ⟨u, hu, _⟩ := normalized_odd_ground_exists hA ho hb hc hn W hsym hfull hhalf
    apply convexSpectrum_first_le (W.normalize hfull) (Nat.succ_pos n) (slab_open ho) (slab_bounded hb) (slab_convex hc)
      (slab_nonempty (lt_trans (neg_lt_zero.mpr hA) hA) hn)
      (mixed_ground_positive hA ho hb hc hn ((positiveWeight hA W).normalize hhalf))
    exact (isEigenfunction_iff (W.normalize hfull)).mpr ⟨u, hu, EventuallyEq.rfl⟩
  · exact normalized_positive_eigenvalue_lower hA ho hb hc hn W hsym hfull hhalf hgap hγ
      (Variational.formVector (scalarMap (W.normalize hfull)) s 1)
      (convexSpectrum_first_positive (W.normalize hfull) (Nat.succ_pos n) (slab_open ho) (slab_bounded hb) (slab_convex hc)
        (slab_nonempty (lt_trans (neg_lt_zero.mpr hA) hA) hn))
      (Variational.formVector_eigen (scalarMap (W.normalize hfull)) s 1)

end HotSpots.Cylinder
