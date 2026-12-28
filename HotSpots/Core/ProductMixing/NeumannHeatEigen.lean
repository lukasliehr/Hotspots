import HotSpots.Heat.Semigroup.NeumannHeatOrder

/-! Heat action on an eigenfunction of the actual weighted Neumann form. -/

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hc : Convex ℝ D) (hn : D.Nonempty)

theorem neumannHeat_formEigenfunction (t : ℝ≥0) {ν : ℝ} {u : graph W}
    (hu : IsFormEigenfunction W ν u) :
    neumannHeat W hd ho hb hc hn t (scalarMap W u) =
      Spectral.heatFactor ν t • scalarMap W u := by
  unfold neumannHeat
  apply Variational.heatOperator_eigenvector
  exact hu

end HotSpots.WeightedSobolev
