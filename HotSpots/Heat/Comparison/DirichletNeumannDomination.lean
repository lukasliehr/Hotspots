import HotSpots.Heat.Semigroup.DirichletHeatOrder
import HotSpots.Heat.Comparison.SubspaceHeatDomination
import HotSpots.Heat.Semigroup.NeumannHeatOrder

/-! Domination of actual compact-test Dirichlet heat by the full Neumann heat
with the same weight, and weak parabolic comparison in the actual space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

include ho hb hc hn

theorem step_le_neumann (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, step W s hs f x ≤ neumannStep W s hs f x := by
  apply resolvent_comparison W ho hb hc hn (space W) (stepLift W s hs f)
    (neumannStepLift W s hs f) f hs.le
  · apply positive_sub_mem_space W ho hb hc hn
      (positivePart_mem_space W ho hb hc hn (stepLift W s hs f).property)
    exact neumannStep_nonnegative W ho hb hc hn s hs f hf
  · exact step_variational W s hs f
  · exact neumannStep_variational W s hs f

theorem heat_le_neumann (t : ℝ≥0) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn t f x ≤ neumannHeat W hd ho hb hc hn t f x := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simp only [heat_zero, neumannHeat_zero, ContinuousLinearMap.id_apply]
    exact Eventually.of_forall fun _ => le_rfl
  · apply OrderL2.le_of_tendsto (heat_euler_tendsto W hd ho hb hc hn t ht f)
      (neumannHeat_euler_tendsto W hd ho hb hc hn t ht f)
    intro j
    exact OrderL2.iterates_le
      (step W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity)))
      (neumannStep W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity)))
      (step_order W ho hb hc hn _ _) (neumannStep_nonnegative W ho hb hc hn _ _)
      (step_le_neumann W ho hb hc hn _ _) f hf (j + 1)

theorem evolution_nonpositive
    (q : ℝ → graph W) (q' : ℝ → ScalarL2 W) (q₀ : ScalarL2 W)
    (hder : ∀ t, 0 < t → HasDerivAt (fun r => scalarMap W (q r)) (q' t) t)
    (hboundary : ∀ t, 0 < t → positivePart W ho hb hc hn (q t) ∈ space W)
    (hweak : ∀ t, 0 < t → ∀ v : space W,
      (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x) →
      inner ℝ (q' t) (scalarMap W v.val) + energy W (q t) v.val ≤ 0)
    (hi : Tendsto (fun t => scalarMap W (q t)) (𝓝[>] 0) (𝓝 q₀))
    (h₀ : ∀ᵐ x ∂W.measure, q₀ x ≤ 0) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂W.measure, scalarMap W (q t) x ≤ 0 :=
  graph_evolution_nonpositive W ho hb hc hn (space W) q q' q₀ hder hboundary hweak hi h₀ ht

end HotSpots.Dirichlet
