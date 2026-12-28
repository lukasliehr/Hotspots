import HotSpots.Heat.Comparison.CylinderTraceOrder
import HotSpots.Heat.Semigroup.CylinderMixedHeatOrder
import HotSpots.Heat.Comparison.SubspaceHeatDomination
import HotSpots.Heat.Semigroup.NeumannHeatOrder

/-! The actual entrance-killed cylinder heat is dominated by full Neumann
heat with the identical weight, via the constructed Euler resolvents. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

theorem mixedStep_le_neumann (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, mixedStep hA ho hb hc hn W s hs f x ≤ neumannStep W s hs f x := by
  apply resolvent_comparison W (domain_open ho) (domain_bounded hb) (domain_convex hc)
    (domain_nonempty hA hn) (mixedSpace hA ho hb hc hn W)
    (mixedStepLift hA ho hb hc hn W s hs f) (neumannStepLift W s hs f) f hs.le
  · apply positive_sub_mem_mixedSpace hA ho hb hc hn W
    exact neumannStep_nonnegative W (domain_open ho) (domain_bounded hb) (domain_convex hc)
      (domain_nonempty hA hn) s hs f hf
  · exact mixedStep_variational hA ho hb hc hn W s hs f
  · exact neumannStep_variational W s hs f

theorem mixedHeat_le_neumann (t : ℝ≥0) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, mixedHeat hA ho hb hc hn W t f x ≤
      neumannHeat W (by omega) (domain_open ho) (domain_bounded hb) (domain_convex hc)
        (domain_nonempty hA hn) t f x := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simp only [mixedHeat_zero, neumannHeat_zero, ContinuousLinearMap.id_apply]
    exact Eventually.of_forall fun _ => le_rfl
  · apply OrderL2.le_of_tendsto (mixedHeat_euler_tendsto hA ho hb hc hn W t ht f)
      (neumannHeat_euler_tendsto W (by omega) (domain_open ho) (domain_bounded hb)
        (domain_convex hc) (domain_nonempty hA hn) t ht f)
    intro j
    exact OrderL2.iterates_le
      (mixedStep hA ho hb hc hn W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity)))
      (neumannStep W ((t : ℝ) / (j + 1)) (div_pos ht (by positivity)))
      (mixedStep_order hA ho hb hc hn W _ _)
      (neumannStep_nonnegative W (domain_open ho) (domain_bounded hb) (domain_convex hc)
        (domain_nonempty hA hn) _ _)
      (mixedStep_le_neumann hA ho hb hc hn W _ _) f hf (j + 1)

theorem mixed_evolution_nonpositive
    (q : ℝ → graph W) (q' : ℝ → ScalarL2 W) (q₀ : ScalarL2 W)
    (hd : ∀ t, 0 < t → HasDerivAt (fun r => scalarMap W (q r)) (q' t) t)
    (htrace : ∀ t, 0 < t → ∀ᵐ y ∂volume.restrict B,
      weightedTrace hA ho hb hc hn W false (q t) y ≤ 0)
    (hweak : ∀ t, 0 < t → ∀ v : mixedSpace hA ho hb hc hn W,
      (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x) →
      inner ℝ (q' t) (scalarMap W v.val) + energy W (q t) v.val ≤ 0)
    (hi : Tendsto (fun t => scalarMap W (q t)) (𝓝[>] 0) (𝓝 q₀))
    (h₀ : ∀ᵐ x ∂W.measure, q₀ x ≤ 0) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂W.measure, scalarMap W (q t) x ≤ 0 :=
  graph_evolution_nonpositive W (domain_open ho) (domain_bounded hb) (domain_convex hc)
    (domain_nonempty hA hn) (mixedSpace hA ho hb hc hn W) q q' q₀ hd
    (fun r hr => positivePart_mem_of_trace_nonpositive hA ho hb hc hn W (q r) (htrace r hr))
    hweak hi h₀ ht

end HotSpots.Cylinder
