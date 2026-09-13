import HotSpots.Foundations.IntervalWeightedEvaluation
import HotSpots.Foundations.IntervalEndpointFormula
import HotSpots.Foundations.WeightedTruncation

/-! The actual weighted left trace is its explicit one-dimensional integral formula. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace HotSpots.Interval
open RealLine WeightedSobolev
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (u : graph W)

theorem weightedRepresentative_hasDerivAt : ∀ᵐ x ∂volume.restrict (Ioo 0 A),
    HasDerivAt (weightedRepresentative hA W u)
      (coordinate (gradientMap W u (point x))) x := by
  have he := (point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    (W.ae_iff.mp (gradient_toBaseGraph_ae W u))
  filter_upwards [representative_hasDerivAt hA (toBaseGraph W u), he] with x hx he
  change Sobolev.gradientMap (domain A) (toBaseGraph W u) (point x) = gradientMap W u (point x) at he
  simpa only [weightedRepresentative, derivative, Function.comp_def, he] using hx

theorem weightedLeftTrace_formula : weightedLeftTrace hA W u =
    leftEndpointValue A (scalarMap W u ∘ point) (coordinate ∘ gradientMap W u ∘ point) := by
  exact (leftEndpointValue_eq hA (representative_ac hA (toBaseGraph W u))
    (weightedRepresentative_ae hA W u)
    ((weightedRepresentative_hasDerivAt hA W u).mono fun _ hx => hx.deriv)).symm

end HotSpots.Interval
