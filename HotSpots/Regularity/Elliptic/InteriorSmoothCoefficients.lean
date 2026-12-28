import HotSpots.Regularity.Elliptic.InteriorCoefficientEntries
import HotSpots.Regularity.DifferenceQuotients.LocalSmoothCoefficient

/-! Smooth coefficient products and a genuine smooth extension of the
positive normal reciprocal near each closed smaller half box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.InteriorPDE
open Rectangles
variable {n : ℕ} {r R : ℝ}

theorem Coefficients.entry_smooth (A : Coefficients n R) (hA : ContDiff ℝ ∞ A.matrix) (i j : Fin (n + 1)) :
    ContDiff ℝ ∞ (A.entry i j) := (entryFunctional i j).contDiff.comp hA

theorem Coefficients.entry_direction_smooth (A : Coefficients n R) (hA : ContDiff ℝ ∞ A.matrix)
    (i j : Fin (n + 1)) (v : Space (n + 1)) : ContDiff ℝ ∞ (fun x => fderiv ℝ (A.entry i j) x v) :=
  ((A.entry_smooth hA i j).fderiv_right (by simp)).clm_apply contDiff_const

end HotSpots.InteriorPDE
