import HotSpots.Regularity.BoundaryH2.BoundaryWeakEquation
import HotSpots.Regularity.BoundaryH2.HalfSpaceDifferenceBound

/-! Arbitrary admissible H1 tests extend to the half space, and their
tangential difference quotients remain admissible in a larger box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles WeakDifference
variable {n : ℕ} {r R h : ℝ} {φ : Space (n + 1) → ℝ} {Dφ : Space (n + 1) → Space (n + 1)}

theorem Admissible.extend_weak (hφ : HasH1Gradient (halfBox n r) φ Dφ)
    (hr : 0 < r) (ha : Admissible r φ) :
    HasH1Gradient (halfSpace n) ((halfBox n r).indicator φ) ((halfBox n r).indicator Dφ) := by
  obtain ⟨K, hc, hK, hz⟩ := ha
  exact hφ.extend_of_scalar_support (halfBox_open n r) (halfBox_subset_halfSpace hr)
    (box_open _ _) (box_bounded _ _) (by rw [halfBox_eq_halfSpace_inter hr]; exact Subset.rfl)
    hc hK hz

theorem Admissible.extend_support (ha : Admissible r φ) :
    ∃ K : Set (Space (n + 1)), IsCompact K ∧ K ⊆ fullBox (n + 1) r ∧
      ∀ᵐ x ∂volume.restrict (halfSpace n), x ∉ K → (halfBox n r).indicator φ x = 0 := by
  obtain ⟨K, hc, hK, hz⟩ := ha
  refine ⟨K, hc, hK, ?_⟩
  have hh := (ae_restrict_iff' (halfBox_open n r).measurableSet).mp hz
  filter_upwards [ae_restrict_of_ae hh] with x hx
  intro hn
  by_cases hm : x ∈ halfBox n r
  · rw [indicator_of_mem hm, hx hm hn]
  · exact indicator_of_notMem hm _

theorem Admissible.difference_support (ha : Admissible r φ) (hsmall : r + |h| < R)
    (a : Fin (n + 1)) (ha' : a ≠ Fin.last n) :
    ∃ K : Set (Space (n + 1)), IsCompact K ∧ K ⊆ fullBox (n + 1) R ∧
      ∀ᵐ x ∂volume.restrict (halfSpace n), x ∉ K →
        -raw (EuclideanSpace.single a 1) (-h) ((halfBox n r).indicator φ) x = 0 := by
  obtain ⟨K, hc, hK, hz⟩ := ha.extend_support
  let L := K ∪ Translation.domain ((-h) • EuclideanSpace.single a 1) K
  refine ⟨L, hc.union ((Homeomorph.addRight ((-h) • EuclideanSpace.single a 1)).isCompact_preimage.mpr hc), ?_, ?_⟩
  · apply (show L ⊆ fullBox (n + 1) r ∪ Translation.domain ((-h) • EuclideanSpace.single a 1)
        (fullBox (n + 1) r) from fun _ hx => hx.elim (fun h => Or.inl (hK h)) (fun h => Or.inr (hK h))).trans
    exact shift_support_subset (by simpa only [abs_neg] using hsmall) a
  · have he := WeakDifference.ae_zero_off (EuclideanSpace.single a 1) (-h)
      (by rw [halfSpace_shift a ha' (-h)]) hz
    filter_upwards [he] with x hx
    intro hn
    rw [hx hn, neg_zero]

end HotSpots.BoundaryPDE
