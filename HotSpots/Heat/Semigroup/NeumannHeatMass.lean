import HotSpots.Heat.Semigroup.NeumannHeatOrder

/-! The constructed Neumann heat flow preserves the weighted integral of
every L2 input. The proof uses its actual constant mode and self-adjointness. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal

namespace HotSpots.FiniteMean

theorem inner_one_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) : inner ℝ f (oneL2 μ) = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [oneL2_ae μ] with x hx
  simp [hx, RCLike.inner_apply]

end HotSpots.FiniteMean

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) (hd : 0 < d) (ho : IsOpen K) (hb : Bornology.IsBounded K)
  (hc : Convex ℝ K) (hn : K.Nonempty)

theorem neumannHeat_symmetric (t : ℝ≥0) : (neumannHeat W hd ho hb hc hn t).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (Variational.heatOperator_selfAdjoint (scalarMap W) (convexSpectrum W hd ho hb hc hn)
      (scalarMap_norm_le_one W) t)

theorem neumannHeat_integral (t : ℝ≥0) (f : ScalarL2 W) :
    (∫ x, neumannHeat W hd ho hb hc hn t f x ∂W.measure) = ∫ x, f x ∂W.measure := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  rw [← FiniteMean.inner_one_eq_integral, ← FiniteMean.inner_one_eq_integral]
  calc
    _ = inner ℝ f (neumannHeat W hd ho hb hc hn t (FiniteMean.oneL2 W.measure)) :=
      neumannHeat_symmetric W hd ho hb hc hn t f (FiniteMean.oneL2 W.measure)
    _ = _ := by rw [neumannHeat_one]

end HotSpots.WeightedSobolev
