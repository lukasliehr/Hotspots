import HotSpots.Regularity.Extension.SmoothWeakArray
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A finite smooth partition on a compact set, with compactly supported
members in the specified bounded open chart neighborhoods. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped ContDiff Manifold

namespace HotSpots
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem exists_finite_smooth_partition {K : Set (Space d)} (hK : IsCompact K)
    (U : ι → Set (Space d)) (ho : ∀ i, IsOpen (U i))
    (hb : ∀ i, Bornology.IsBounded (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ φ : ι → SmoothWeakArray.Test d,
      (∀ i, tsupport (φ i) ⊆ U i) ∧
      (∀ i x, 0 ≤ φ i x) ∧ (∀ x ∈ K, ∑ i, φ i x = 1) := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Space d)) hK.isClosed U ho hcover
  let φ : ι → SmoothWeakArray.Test d := fun i =>
    { toFun := ρ i
      smooth := (ρ i).contMDiff.contDiff
      compact := isCompact_of_isClosed_isBounded isClosed_closure ((hb i).subset (hρ i))
      supported := subset_univ _ }
  refine ⟨φ, hρ, ?_, ?_⟩
  · intro i x
    exact ρ.nonneg i x
  · intro x hx
    exact ρ.sum_finsupport' x hx (Finset.subset_univ _)

end HotSpots
