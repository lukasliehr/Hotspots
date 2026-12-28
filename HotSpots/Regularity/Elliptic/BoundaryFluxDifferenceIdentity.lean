import HotSpots.Regularity.Elliptic.BoundaryAdmissibleShift
import HotSpots.Regularity.BoundaryH2.BoundaryLocalizedIdentity

/-! Exact differentiation identity for the original full-test flux equation.
All tests are actual H1 functions; they may meet the physical flat face. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles WeakDifference
variable {n : ℕ} {r R h : ℝ}

def FluxEquation (R : ℝ) (W : Space (n + 1) → Space (n + 1)) (f : Space (n + 1) → ℝ) : Prop :=
  ∀ (φ : Space (n + 1) → ℝ) (Dφ : Space (n + 1) → Space (n + 1)),
    HasH1Gradient (halfBox n R) φ Dφ → Admissible R φ →
      (∫ x in halfBox n R, inner ℝ (W x) (Dφ x)) = ∫ x in halfBox n R, f x * φ x

theorem FluxEquation.difference_identity {W : Space (n + 1) → Space (n + 1)} {f : Space (n + 1) → ℝ}
    (heq : FluxEquation R W f) (hW : MemLp W 2 (volume.restrict (halfBox n R)))
    (hf : MemLp f 2 (volume.restrict (halfBox n R))) (hr : 0 < r) (hsmall : r + |h| < R)
    {φ : Space (n + 1) → ℝ} {Dφ : Space (n + 1) → Space (n + 1)}
    (hφ : HasH1Gradient (halfBox n r) φ Dφ) (hs : Admissible r φ)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    (∫ x in halfBox n r, inner ℝ (raw (EuclideanSpace.single a 1) h W x) (Dφ x)) =
      ∫ x in halfBox n r, raw (EuclideanSpace.single a 1) h f x * φ x := by
  let v := EuclideanSpace.single a (1 : ℝ)
  let φ₀ := (halfBox n r).indicator φ
  let Dφ₀ := (halfBox n r).indicator Dφ
  have hR : 0 < R := by linarith [abs_nonneg h]
  have hrR : r ≤ R := by linarith [abs_nonneg h]
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  have hv := hs.extend_weak hφ hr
  have hd := (WeakDifference.hasH1Gradient hv v (-h) Subset.rfl
    (by rw [halfSpace_shift a ha (-h)])).neg
  obtain ⟨K, hc, hK, hz⟩ := hs.difference_support hsmall a ha
  have he := heq (-raw v (-h) φ₀) (-raw v (-h) Dφ₀) (hd.restrict (halfBox_subset_halfSpace hR))
    ⟨K, hc, hK, ae_restrict_of_ae_restrict_of_subset (halfBox_subset_halfSpace hR) hz⟩
  rw [← integral_indicator_inner (halfBox_open n R).measurableSet (halfBox_subset_halfSpace hR),
    ← integral_indicator_mul (halfBox_open n R).measurableSet (halfBox_subset_halfSpace hR)] at he
  simp only [Pi.neg_apply, inner_neg_right, mul_neg, integral_neg] at he
  have hw := InvariantDifference.integral_raw v (halfSpace_shift a ha) h
    (indicator_memLp (halfBox_open n R).measurableSet hW) hv.2.1
  have hfs : (∫ x in halfSpace n, raw v h ((halfBox n R).indicator f) x * φ₀ x) =
      -(∫ x in halfSpace n, (halfBox n R).indicator f x * raw v (-h) φ₀ x) := by
    have ht := InvariantDifference.integral_raw v (halfSpace_shift a ha) h
      (indicator_memLp (halfBox_open n R).measurableSet hf) hv.1
    convert ht using 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring
    · congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring
  change (∫ x in halfSpace n, inner ℝ (raw v h ((halfBox n R).indicator W) x) (Dφ₀ x)) =
    -(∫ x in halfSpace n, inner ℝ ((halfBox n R).indicator W x) (raw v (-h) Dφ₀ x)) at hw
  have hid : (∫ x in halfSpace n, inner ℝ (raw v h ((halfBox n R).indicator W) x) (Dφ₀ x)) =
      ∫ x in halfSpace n, raw v h ((halfBox n R).indicator f) x * φ₀ x := by
    linarith only [he, hw, hfs]
  have hi (g : Space (n + 1) → ℝ) :
      (∫ x in halfSpace n, g x * (halfBox n r).indicator φ x) = ∫ x in halfBox n r, g x * φ x := by
    simpa only [mul_comm] using integral_indicator_mul (halfBox_open n r).measurableSet (halfBox_subset_halfSpace hr) φ g
  change (∫ x in halfSpace n, inner ℝ (raw v h ((halfBox n R).indicator W) x) ((halfBox n r).indicator Dφ x)) =
      ∫ x in halfSpace n, raw v h ((halfBox n R).indicator f) x * (halfBox n r).indicator φ x at hid
  rw [integral_inner_indicator (halfBox_open n r).measurableSet (halfBox_subset_halfSpace hr), hi] at hid
  convert hid using 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    rw [raw_indicator _ _ _ (hsub hx) (halfBox_shift hr hsmall a ha hx)]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    rw [raw_indicator _ _ _ (hsub hx) (halfBox_shift hr hsmall a ha hx)]

end HotSpots.BoundaryPDE
