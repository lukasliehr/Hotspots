import HotSpots.Regularity.BoundaryH2.BoundaryNormalRecovery
import HotSpots.Regularity.DifferenceQuotients.LocalSmoothCoefficient

/-! Smooth coefficient products and a genuine smooth extension of the
positive normal reciprocal near each closed smaller half box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.BoundaryPDE
open Rectangles
variable {n : ℕ} {r R : ℝ}

theorem Coefficients.entry_smooth (A : Coefficients n R) (hA : ContDiff ℝ ∞ A.matrix) (i j : Fin (n + 1)) :
    ContDiff ℝ ∞ (A.entry i j) := (entryFunctional i j).contDiff.comp hA

theorem Coefficients.entry_direction_smooth (A : Coefficients n R) (hA : ContDiff ℝ ∞ A.matrix)
    (i j : Fin (n + 1)) (v : Space (n + 1)) : ContDiff ℝ ∞ (fun x => fderiv ℝ (A.entry i j) x v) :=
  ((A.entry_smooth hA i j).fderiv_right (by simp)).clm_apply contDiff_const

theorem Coefficients.normalReciprocal_extension (A : Coefficients n R) (hA : ContDiff ℝ ∞ A.matrix)
    (hr : 0 < r) (hrR : r < R) :
    ∃ ρ : Space (n + 1) → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ x ∈ halfBox n r,
      ρ x = A.normalReciprocal x ∧ fderiv ℝ ρ x = fderiv ℝ A.normalReciprocal x := by
  let η := A.entry (Fin.last n) (Fin.last n)
  have hη : ContDiff ℝ ∞ η := A.entry_smooth hA _ _
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR.le) (fun _ => hrR.le)
  have hlower : closure (halfBox n R) ⊆ {x | A.ellipticity ≤ η x} :=
    closure_minimal (fun x hx => A.diagonal_lower (Fin.last n) hx)
      (isClosed_le continuous_const hη.continuous)
  let O := fullBox (n + 1) (R + 1) ∩ {x | A.ellipticity / 2 < η x}
  have hO : IsOpen O := (box_open _ _).inter (isOpen_lt continuous_const hη.continuous)
  have hbO : Bornology.IsBounded O := (box_bounded (fun _ : Fin (n + 1) => -(R + 1)) (fun _ => R + 1)).subset inter_subset_left
  have hDO : closure (halfBox n r) ⊆ O := by
    intro x hx
    constructor
    · apply closure_fullBox_subset (show r < R + 1 by linarith)
      apply closure_mono (show halfBox n r ⊆ fullBox (n + 1) r from by
        rw [halfBox_eq_halfSpace_inter hr]; exact inter_subset_right)
      exact hx
    · have he : A.ellipticity ≤ η x := hlower (closure_mono hsub hx)
      change A.ellipticity / 2 < η x
      linarith [A.ellipticity_pos]
  have hrec : ContDiffOn ℝ ∞ A.normalReciprocal O := by
    apply hη.contDiffOn.inv
    intro x hx
    have he : A.ellipticity / 2 < η x := hx.2
    exact (show 0 < η x by linarith [A.ellipticity_pos]).ne'
  obtain ⟨ρ, hρ, _, he⟩ := Mollification.exists_smooth_extension hO hbO
    (halfBox_bounded n r).isCompact_closure hDO hrec
  refine ⟨ρ, hρ, ?_⟩
  intro x hx
  have hn : ρ =ᶠ[𝓝 x] A.normalReciprocal :=
    ((halfBox_open n r).eventually_mem hx).mono (fun y hy => he y (subset_closure hy))
  exact ⟨he x (subset_closure hx), hn.fderiv_eq⟩

end HotSpots.BoundaryPDE
