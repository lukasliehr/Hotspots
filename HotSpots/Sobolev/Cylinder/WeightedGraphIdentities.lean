import HotSpots.Sobolev.Calculus.WeightedTruncation

/-! Inverse and representative identities for the canonical change between
weighted and unweighted weak graphs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K)

theorem toBaseGraph_injective : Function.Injective (toBaseGraph W) := (graphEquiv W).symm.injective

@[simp] theorem toBase_fromBase (u : Sobolev.graph K) :
    toBaseGraph W (fromBaseGraph W u) = u := (graphEquiv W).symm_apply_apply u

@[simp] theorem fromBase_toBase (u : graph W) :
    fromBaseGraph W (toBaseGraph W u) = u := (graphEquiv W).apply_symm_apply u

theorem scalar_fromBaseGraph_ae (u : Sobolev.graph K) :
    scalarMap W (fromBaseGraph W u) =ᵐ[W.measure] Sobolev.scalarMap K u :=
  W.fromBase_ae ℝ (Sobolev.scalarMap K u)

theorem gradient_fromBaseGraph_ae (u : Sobolev.graph K) :
    gradientMap W (fromBaseGraph W u) =ᵐ[W.measure] Sobolev.gradientMap K u :=
  W.fromBase_ae (Space d) (Sobolev.gradientMap K u)

end HotSpots.WeightedSobolev
