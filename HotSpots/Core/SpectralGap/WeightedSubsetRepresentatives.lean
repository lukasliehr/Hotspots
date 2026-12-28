import HotSpots.Sobolev.Cylinder.WeightedGraphIdentities
import HotSpots.Sobolev.Compactness.WeightRestriction

/-! Transfer of actual almost-everywhere representatives from a weighted
domain to any bounded positive weight on a smaller domain. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K U : Set (Space d)} (W : Weight K) (V : Weight U) (hUK : U ⊆ K)

include hUK in
theorem subset_ae {P : Space d → Prop} (hP : ∀ᵐ z ∂W.measure, P z) : ∀ᵐ z ∂V.measure, P z :=
  V.ae_iff.mpr ((W.ae_iff.mp hP).filter_mono (ae_mono (Measure.restrict_mono hUK le_rfl)))

include hUK in
theorem scalar_fromBase_subset (u : Sobolev.graph K) :
    scalarMap W (fromBaseGraph W u) =ᵐ[V.measure] Sobolev.scalarMap K u :=
  subset_ae W V hUK (scalar_fromBaseGraph_ae W u)

include hUK in
theorem gradient_fromBase_subset (u : Sobolev.graph K) :
    gradientMap W (fromBaseGraph W u) =ᵐ[V.measure] Sobolev.gradientMap K u :=
  subset_ae W V hUK (gradient_fromBaseGraph_ae W u)

end HotSpots.WeightedSobolev
