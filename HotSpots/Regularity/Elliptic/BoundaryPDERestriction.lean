import HotSpots.Regularity.BoundaryH2.BoundaryPDEData
import HotSpots.Regularity.Elliptic.BoundaryAdmissibleShift
import HotSpots.Regularity.BoundaryH2.BoundaryLocalizedIdentity

/-! Restrict the actual full-test boundary equation to a smaller half box.
Admissible tests are extended only across artificial faces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles
variable {n : ℕ} {r R : ℝ}

theorem WeakEquation.restrict {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    {Du G : Space (n + 1) → Space (n + 1)} {f : Space (n + 1) → ℝ}
    (heq : WeakEquation R A Du f G) (hr : 0 < r) (hrR : r ≤ R) : WeakEquation r A Du f G := by
  intro φ Dφ hφ hs
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  have hv := hs.extend_weak hφ hr
  obtain ⟨K, hc, hK, hz⟩ := hs.extend_support
  have hkR : K ⊆ fullBox (n + 1) R := hK.trans (box_subset (fun _ => neg_le_neg hrR) (fun _ => hrR))
  have he := heq ((halfBox n r).indicator φ) ((halfBox n r).indicator Dφ)
    (hv.restrict (halfBox_subset_halfSpace (hr.trans_le hrR)))
    ⟨K, hc, hkR, ae_restrict_of_ae_restrict_of_subset (halfBox_subset_halfSpace (hr.trans_le hrR)) hz⟩
  have hi : (∫ x in halfBox n R, f x * (halfBox n r).indicator φ x) = ∫ x in halfBox n r, f x * φ x := by
    simpa only [mul_comm] using integral_indicator_mul (halfBox_open n r).measurableSet hsub φ f
  rwa [integral_inner_indicator (halfBox_open n r).measurableSet hsub, hi,
    integral_inner_indicator (halfBox_open n r).measurableSet hsub] at he

def Coefficients.restrict (A : Coefficients n R) (hrR : r ≤ R) : Coefficients n r where
  matrix := A.matrix
  regular := A.regular.mono (box_subset (halfLower_antitone hrR) (fun _ => hrR))
  bound := A.bound
  derivBound := A.derivBound
  bound_nonneg := A.bound_nonneg
  derivBound_nonneg := A.derivBound_nonneg
  bounded := fun x hx => A.bounded x (box_subset (halfLower_antitone hrR) (fun _ => hrR) hx)
  deriv_bounded := fun x hx => A.deriv_bounded x (box_subset (halfLower_antitone hrR) (fun _ => hrR) hx)
  ellipticity := A.ellipticity
  ellipticity_pos := A.ellipticity_pos
  elliptic := fun x hx => A.elliptic x (box_subset (halfLower_antitone hrR) (fun _ => hrR) hx)

def Solution.restrict {A : Coefficients n R} (z : Solution A) (hr : 0 < r) (hrR : r ≤ R) : Solution (A.restrict hrR) where
  u := z.u
  Du := z.Du
  f := z.f
  G := z.G
  DG := z.DG
  weak := z.weak.restrict (box_subset (halfLower_antitone hrR) (fun _ => hrR))
  source := z.source.mono_measure (Measure.restrict_mono_set volume (box_subset (halfLower_antitone hrR) (fun _ => hrR)))
  vector := z.vector.mono_measure (Measure.restrict_mono_set volume (box_subset (halfLower_antitone hrR) (fun _ => hrR)))
  vector_weak := fun i => (z.vector_weak i).restrict (box_subset (halfLower_antitone hrR) (fun _ => hrR))
  equation := z.equation.restrict hr hrR

end HotSpots.BoundaryPDE
