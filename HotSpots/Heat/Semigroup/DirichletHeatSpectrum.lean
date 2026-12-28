import HotSpots.Heat.Semigroup.DirichletHeatOrder
import HotSpots.Core.Interval.SpectralHeatDecay

/-! Spectral identities and ground-rate decay of the actual Dirichlet heat. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem heat_add (t s : ℝ≥0) :
    heat W hd ho hb hc hn (t + s) = (heat W hd ho hb hc hn t).comp (heat W hd ho hb hc hn s) :=
  Variational.heatOperator_add (V := space W) (H := ScalarL2 W) _ _ _ _ _

theorem heat_selfAdjoint (t : ℝ≥0) : IsSelfAdjoint (heat W hd ho hb hc hn t) :=
  Variational.heatOperator_selfAdjoint (V := space W) (H := ScalarL2 W) _ _ _ _

theorem heat_continuous (f : ScalarL2 W) : Continuous (fun t : ℝ≥0 => heat W hd ho hb hc hn t f) :=
  Variational.heatOperator_continuous (V := space W) (H := ScalarL2 W) _ _ _ _

theorem heat_hasSum (t : ℝ≥0) (f : ScalarL2 W) :
    HasSum (fun j => (Spectral.heatFactor (value W hd ho hb hc hn j) t *
      inner ℝ f ((spectrum W hd ho hb hc hn).basis j)) • (spectrum W hd ho hb hc hn).basis j)
      (heat W hd ho hb hc hn t f) :=
  Variational.heatOperator_hasSum (V := space W) (H := ScalarL2 W) _ _ _ _ _

theorem heat_mem_range (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    heat W hd ho hb hc hn t f ∈ Set.range (inclusion W) :=
  Variational.heat_mem_range (V := space W) (H := ScalarL2 W) _ _ _
    (scalar_inclusion_injective W ho) _ ht _

theorem heat_norm_le_ground (t : ℝ≥0) (f : ScalarL2 W) :
    ‖heat W hd ho hb hc hn t f‖ ≤ Spectral.heatFactor (value W hd ho hb hc hn 0) t * ‖f‖ := by
  unfold heat Variational.heatOperator value
  apply Spectral.heat_norm_le_of_lower_bound
  intro j
  exact Variational.formValue_monotone (V := space W) (H := ScalarL2 W) _ _ (Nat.zero_le j)

theorem value_ge_ground (j : ℕ) : value W hd ho hb hc hn 0 ≤ value W hd ho hb hc hn j :=
  Variational.formValue_monotone (V := space W) (H := ScalarL2 W) _ _ (Nat.zero_le j)

omit W in
theorem ordinary_value_positive (j : ℕ) : 0 < value (OrdinaryNeumann.weight D) hd ho hb hc hn j :=
  (ordinary_ground_positive hd ho hb hc hn).trans_le (value_ge_ground _ hd ho hb hc hn j)

end HotSpots.Dirichlet
