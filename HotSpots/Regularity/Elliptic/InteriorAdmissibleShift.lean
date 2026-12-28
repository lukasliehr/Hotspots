import HotSpots.Regularity.BoundaryH2.InteriorWeakEquation
import HotSpots.Regularity.BoundaryH2.WholeSpaceDifferenceBound

/-! The corresponding interior argument uses compact H1 tests and all
coordinate directions on the full box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
open Rectangles WeakDifference
variable {n : ℕ} {r R h : ℝ} {φ : Space (n + 1) → ℝ} {Dφ : Space (n + 1) → Space (n + 1)}

theorem Admissible.extend_weak (hφ : HasH1Gradient (interiorBox n r) φ Dφ)
    (hr : 0 < r) (ha : Admissible r φ) :
    HasH1Gradient (wholeSpace n) ((interiorBox n r).indicator φ) ((interiorBox n r).indicator Dφ) := by
  obtain ⟨K, hc, hK, hz⟩ := ha
  exact hφ.extend_of_scalar_support (interiorBox_open n r) (interiorBox_subset_wholeSpace hr)
    (box_open _ _) (box_bounded _ _) (by rw [interiorBox_eq_wholeSpace_inter hr]; exact Subset.rfl)
    hc hK hz

theorem Admissible.extend_support (ha : Admissible r φ) :
    ∃ K : Set (Space (n + 1)), IsCompact K ∧ K ⊆ fullBox (n + 1) r ∧
      ∀ᵐ x ∂volume.restrict (wholeSpace n), x ∉ K → (interiorBox n r).indicator φ x = 0 := by
  obtain ⟨K, hc, hK, hz⟩ := ha
  refine ⟨K, hc, hK, ?_⟩
  have hh := (ae_restrict_iff' (interiorBox_open n r).measurableSet).mp hz
  filter_upwards [ae_restrict_of_ae hh] with x hx
  intro hn
  by_cases hm : x ∈ interiorBox n r
  · rw [indicator_of_mem hm, hx hm hn]
  · exact indicator_of_notMem hm _

theorem Admissible.difference_support (ha : Admissible r φ) (hsmall : r + |h| < R)
    (a : Fin (n + 1)) :
    ∃ K : Set (Space (n + 1)), IsCompact K ∧ K ⊆ fullBox (n + 1) R ∧
      ∀ᵐ x ∂volume.restrict (wholeSpace n), x ∉ K →
        -raw (EuclideanSpace.single a 1) (-h) ((interiorBox n r).indicator φ) x = 0 := by
  obtain ⟨K, hc, hK, hz⟩ := ha.extend_support
  let L := K ∪ Translation.domain ((-h) • EuclideanSpace.single a 1) K
  refine ⟨L, hc.union ((Homeomorph.addRight ((-h) • EuclideanSpace.single a 1)).isCompact_preimage.mpr hc), ?_, ?_⟩
  · apply (show L ⊆ fullBox (n + 1) r ∪ Translation.domain ((-h) • EuclideanSpace.single a 1)
        (fullBox (n + 1) r) from fun _ hx => hx.elim (fun h => Or.inl (hK h)) (fun h => Or.inr (hK h))).trans
    exact shift_support_subset (by simpa only [abs_neg] using hsmall) a
  · have he := WeakDifference.ae_zero_off (EuclideanSpace.single a 1) (-h)
      (by rw [wholeSpace_shift a (-h)]) hz
    filter_upwards [he] with x hx
    intro hn
    rw [hx hn, neg_zero]

end HotSpots.InteriorPDE
