import HotSpots.Regularity.Elliptic.WeightedNeumannEquation
import HotSpots.Regularity.SmoothHeat.ClassicalH1Gradient

/-! A classical C1 representative inherits the actual full weak Neumann
equation by uniqueness of distributional gradients. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)} {w F v : Space d → ℝ}

theorem NeumannEquation.contDiff_representative (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (u : Sobolev.graph D) (hv : ContDiff ℝ 1 v)
    (he : Sobolev.scalarMap D u =ᵐ[volume.restrict D] v)
    (h : NeumannEquation D w (Sobolev.gradientMap D u) F) :
    NeumannEquation D w (gradient v) F := by
  have hu : HasH1Gradient D v (Sobolev.gradientMap D u) :=
    (Sobolev.hasH1Gradient u).congr he EventuallyEq.rfl
  have hg := hu.unique (bounded_contDiff_hasH1Gradient hD hb hv) hD
  exact h.congr hg EventuallyEq.rfl

end HotSpots
