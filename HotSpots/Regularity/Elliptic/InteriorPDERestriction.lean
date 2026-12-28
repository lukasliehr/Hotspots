import HotSpots.Regularity.BoundaryH2.InteriorPDEData
import HotSpots.Regularity.Elliptic.InteriorAdmissibleShift
import HotSpots.Regularity.BoundaryH2.InteriorLocalizedIdentity

/-! The corresponding interior argument uses compact H1 tests and all
coordinate directions on the full box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
open Rectangles
open BoundaryPDE (integral_indicator_inner integral_indicator_mul integral_inner_indicator raw_indicator indicator_memLp)
variable {n : ℕ} {r R : ℝ}

theorem WeakEquation.restrict {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    {Du G : Space (n + 1) → Space (n + 1)} {f : Space (n + 1) → ℝ}
    (heq : WeakEquation R A Du f G) (hr : 0 < r) (hrR : r ≤ R) : WeakEquation r A Du f G := by
  intro φ Dφ hφ hs
  have hsub : interiorBox n r ⊆ interiorBox n R := box_subset (interiorLower_antitone hrR) (fun _ => hrR)
  have hv := hs.extend_weak hφ hr
  obtain ⟨K, hc, hK, hz⟩ := hs.extend_support
  have hkR : K ⊆ fullBox (n + 1) R := hK.trans (box_subset (fun _ => neg_le_neg hrR) (fun _ => hrR))
  have he := heq ((interiorBox n r).indicator φ) ((interiorBox n r).indicator Dφ)
    (hv.restrict (interiorBox_subset_wholeSpace (hr.trans_le hrR)))
    ⟨K, hc, hkR, ae_restrict_of_ae_restrict_of_subset (interiorBox_subset_wholeSpace (hr.trans_le hrR)) hz⟩
  have hi : (∫ x in interiorBox n R, f x * (interiorBox n r).indicator φ x) = ∫ x in interiorBox n r, f x * φ x := by
    simpa only [mul_comm] using integral_indicator_mul (interiorBox_open n r).measurableSet hsub φ f
  rwa [integral_inner_indicator (interiorBox_open n r).measurableSet hsub, hi,
    integral_inner_indicator (interiorBox_open n r).measurableSet hsub] at he

def Coefficients.restrict (A : Coefficients n R) (hrR : r ≤ R) : Coefficients n r where
  matrix := A.matrix
  regular := A.regular.mono (box_subset (interiorLower_antitone hrR) (fun _ => hrR))
  bound := A.bound
  derivBound := A.derivBound
  bound_nonneg := A.bound_nonneg
  derivBound_nonneg := A.derivBound_nonneg
  bounded := fun x hx => A.bounded x (box_subset (interiorLower_antitone hrR) (fun _ => hrR) hx)
  deriv_bounded := fun x hx => A.deriv_bounded x (box_subset (interiorLower_antitone hrR) (fun _ => hrR) hx)
  ellipticity := A.ellipticity
  ellipticity_pos := A.ellipticity_pos
  elliptic := fun x hx => A.elliptic x (box_subset (interiorLower_antitone hrR) (fun _ => hrR) hx)

def Solution.restrict {A : Coefficients n R} (z : Solution A) (hr : 0 < r) (hrR : r ≤ R) : Solution (A.restrict hrR) where
  u := z.u
  Du := z.Du
  f := z.f
  G := z.G
  DG := z.DG
  weak := z.weak.restrict (box_subset (interiorLower_antitone hrR) (fun _ => hrR))
  source := z.source.mono_measure (Measure.restrict_mono_set volume (box_subset (interiorLower_antitone hrR) (fun _ => hrR)))
  vector := z.vector.mono_measure (Measure.restrict_mono_set volume (box_subset (interiorLower_antitone hrR) (fun _ => hrR)))
  vector_weak := fun i => (z.vector_weak i).restrict (box_subset (interiorLower_antitone hrR) (fun _ => hrR))
  equation := z.equation.restrict hr hrR

end HotSpots.InteriorPDE
