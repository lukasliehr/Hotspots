import HotSpots.Heat.Approximation.UniformFormEuler
import HotSpots.Heat.Semigroup.NeumannHeatOrder

/-! The uniform Euler error for the actual weighted Neumann heat operator. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped NNReal

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K) (hd : 0 < d)
  (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

theorem neumannHeat_uniform_euler (t : ℝ≥0) (ht : 0 < t) (n : ℕ) (f : ScalarL2 W) :
    ‖(neumannStep W ((t : ℝ) / (n + 1)) (div_pos ht (by positivity)))^[n + 1] f -
        neumannHeat W hd ho hb hc hn t f‖ ≤ Spectral.eulerError n * ‖f‖ :=
  Variational.eulerApprox_uniform_bound (scalarMap W) (convexSpectrum W hd ho hb hc hn)
    (scalarMap_norm_le_one W) t ht n f

end HotSpots.WeightedSobolev
