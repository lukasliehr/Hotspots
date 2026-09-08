import HotSpots.Foundations.LocalWeightEllipticRegularity
import HotSpots.Foundations.SlabAffine

/-! A classical C1 representative inherits the actual full weak Neumann
equation by uniqueness of distributional gradients. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)} {w F v : Space d → ℝ}

theorem bounded_contDiff_hasH1Gradient (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hv : ContDiff ℝ 1 v) : HasH1Gradient D v (gradient v) :=
  hasH1Gradient_of_contDiff hv
    (memLp_of_continuousOn_closure hD hb hv.continuous.continuousOn)
    (memLp_of_continuousOn_closure hD hb (continuous_gradient hv).continuousOn)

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
