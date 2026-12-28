import HotSpots.Core.SpectralGap.WeightedSubsetRepresentatives
import HotSpots.Sobolev.Cylinder.SobolevRestriction

/-! Restriction between actual weighted graphs on nested domains, with
the original scalar and gradient representatives on the smaller domain. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K U : Set (Space d)} (W : Weight K) (V : Weight U) (hUK : U ⊆ K)

def restrictTo : graph W →L[ℝ] graph V :=
  (fromBaseGraph V).comp ((Sobolev.restrict hUK).comp (toBaseGraph W))

theorem restrictTo_scalar (u : graph W) :
    scalarMap V (restrictTo W V hUK u) =ᵐ[V.measure] scalarMap W u := by
  apply (scalar_fromBaseGraph_ae V _).trans
  apply (V.absolutelyContinuous.ae_eq (Sobolev.restrict_scalar hUK (toBaseGraph W u))).trans
  exact subset_ae W V hUK (scalar_toBaseGraph_ae W u)

theorem restrictTo_gradient (u : graph W) :
    gradientMap V (restrictTo W V hUK u) =ᵐ[V.measure] gradientMap W u := by
  apply (gradient_fromBaseGraph_ae V _).trans
  apply (V.absolutelyContinuous.ae_eq (Sobolev.restrict_gradient hUK (toBaseGraph W u))).trans
  exact subset_ae W V hUK (gradient_toBaseGraph_ae W u)

theorem restrictTo_toBase (u : graph W) :
    toBaseGraph V (restrictTo W V hUK u) = Sobolev.restrict hUK (toBaseGraph W u) :=
  toBase_fromBase V _

end HotSpots.WeightedSobolev
