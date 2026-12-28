import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! Continuous maps on the actual convex-domain graph are determined
by their values on the proved dense smooth pairs. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)} {E : Type*} [TopologicalSpace E] [T2Space E]

theorem continuous_ext_of_smoothPairs (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) {F G : graph K → E} (hF : Continuous F) (hG : Continuous G)
    (he : EqOn F G (smoothPairs K)) (u : graph K) : F u = G u := by
  have hmem := ofHasH1Gradient_mem_closure_smoothPairs ho hb hc hn (hasH1Gradient u)
  have hu : ofHasH1Gradient (hasH1Gradient u) = u :=
    scalarMap_injective ho (MeasureTheory.Lp.ext (scalar_ofHasH1Gradient (hasH1Gradient u)))
  rw [hu] at hmem
  exact (he.of_subset_closure hF.continuousOn hG.continuousOn subset_closure (Subset.refl _)) hmem

end HotSpots.Sobolev
