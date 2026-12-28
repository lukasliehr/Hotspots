import HotSpots.Regularity.Elliptic.InteriorAdmissibleShift
import HotSpots.Regularity.BoundaryH2.InteriorLocalizedIdentity

/-! The corresponding interior argument uses compact H1 tests and all
coordinate directions on the full box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
open Rectangles WeakDifference
open BoundaryPDE (integral_indicator_inner integral_indicator_mul integral_inner_indicator raw_indicator indicator_memLp)
variable {n : ℕ} {r R h : ℝ}

def FluxEquation (R : ℝ) (W : Space (n + 1) → Space (n + 1)) (f : Space (n + 1) → ℝ) : Prop :=
  ∀ (φ : Space (n + 1) → ℝ) (Dφ : Space (n + 1) → Space (n + 1)),
    HasH1Gradient (interiorBox n R) φ Dφ → Admissible R φ →
      (∫ x in interiorBox n R, inner ℝ (W x) (Dφ x)) = ∫ x in interiorBox n R, f x * φ x

theorem FluxEquation.difference_identity {W : Space (n + 1) → Space (n + 1)} {f : Space (n + 1) → ℝ}
    (heq : FluxEquation R W f) (hW : MemLp W 2 (volume.restrict (interiorBox n R)))
    (hf : MemLp f 2 (volume.restrict (interiorBox n R))) (hr : 0 < r) (hsmall : r + |h| < R)
    {φ : Space (n + 1) → ℝ} {Dφ : Space (n + 1) → Space (n + 1)}
    (hφ : HasH1Gradient (interiorBox n r) φ Dφ) (hs : Admissible r φ)
    (a : Fin (n + 1)) :
    (∫ x in interiorBox n r, inner ℝ (raw (EuclideanSpace.single a 1) h W x) (Dφ x)) =
      ∫ x in interiorBox n r, raw (EuclideanSpace.single a 1) h f x * φ x := by
  let v := EuclideanSpace.single a (1 : ℝ)
  let φ₀ := (interiorBox n r).indicator φ
  let Dφ₀ := (interiorBox n r).indicator Dφ
  have hR : 0 < R := by linarith [abs_nonneg h]
  have hrR : r ≤ R := by linarith [abs_nonneg h]
  have hsub : interiorBox n r ⊆ interiorBox n R := box_subset (interiorLower_antitone hrR) (fun _ => hrR)
  have hv := hs.extend_weak hφ hr
  have hd := (WeakDifference.hasH1Gradient hv v (-h) Subset.rfl
    (by rw [wholeSpace_shift a (-h)])).neg
  obtain ⟨K, hc, hK, hz⟩ := hs.difference_support hsmall a
  have he := heq (-raw v (-h) φ₀) (-raw v (-h) Dφ₀) (hd.restrict (interiorBox_subset_wholeSpace hR))
    ⟨K, hc, hK, ae_restrict_of_ae_restrict_of_subset (interiorBox_subset_wholeSpace hR) hz⟩
  rw [← integral_indicator_inner (interiorBox_open n R).measurableSet (interiorBox_subset_wholeSpace hR),
    ← integral_indicator_mul (interiorBox_open n R).measurableSet (interiorBox_subset_wholeSpace hR)] at he
  simp only [Pi.neg_apply, inner_neg_right, mul_neg, integral_neg] at he
  have hw := InvariantDifference.integral_raw v (wholeSpace_shift a) h
    (indicator_memLp (interiorBox_open n R).measurableSet hW) hv.2.1
  have hfs : (∫ x in wholeSpace n, raw v h ((interiorBox n R).indicator f) x * φ₀ x) =
      -(∫ x in wholeSpace n, (interiorBox n R).indicator f x * raw v (-h) φ₀ x) := by
    have ht := InvariantDifference.integral_raw v (wholeSpace_shift a) h
      (indicator_memLp (interiorBox_open n R).measurableSet hf) hv.1
    convert ht using 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring
    · congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring
  change (∫ x in wholeSpace n, inner ℝ (raw v h ((interiorBox n R).indicator W) x) (Dφ₀ x)) =
    -(∫ x in wholeSpace n, inner ℝ ((interiorBox n R).indicator W x) (raw v (-h) Dφ₀ x)) at hw
  have hid : (∫ x in wholeSpace n, inner ℝ (raw v h ((interiorBox n R).indicator W) x) (Dφ₀ x)) =
      ∫ x in wholeSpace n, raw v h ((interiorBox n R).indicator f) x * φ₀ x := by
    linarith only [he, hw, hfs]
  have hi (g : Space (n + 1) → ℝ) :
      (∫ x in wholeSpace n, g x * (interiorBox n r).indicator φ x) = ∫ x in interiorBox n r, g x * φ x := by
    simpa only [mul_comm] using integral_indicator_mul (interiorBox_open n r).measurableSet (interiorBox_subset_wholeSpace hr) φ g
  change (∫ x in wholeSpace n, inner ℝ (raw v h ((interiorBox n R).indicator W) x) ((interiorBox n r).indicator Dφ x)) =
      ∫ x in wholeSpace n, raw v h ((interiorBox n R).indicator f) x * (interiorBox n r).indicator φ x at hid
  rw [integral_inner_indicator (interiorBox_open n r).measurableSet (interiorBox_subset_wholeSpace hr), hi] at hid
  convert hid using 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (interiorBox_open n r).measurableSet] with x hx
    rw [raw_indicator _ _ _ (hsub hx) (interiorBox_shift hr hsmall a hx)]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (interiorBox_open n r).measurableSet] with x hx
    rw [raw_indicator _ _ _ (hsub hx) (interiorBox_shift hr hsmall a hx)]

end HotSpots.InteriorPDE
