import HotSpots.Heat.Approximation.InnerHeatOperators

/-! Strong heat convergence under inner exhaustion, without nestedness. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.InnerDomain
open WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D)

theorem actual_inner_heat_convergence (hd : 0 < d) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    {A : ℕ → Set (Space d)} (hA : ∀ j, IsOpen (A j)) (hAD : ∀ j, A j ⊆ D)
    (hcA : ∀ j, Convex ℝ (A j)) (hnA : ∀ j, (A j).Nonempty)
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ A j)
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    Tendsto (fun j => extendedHeat W hd (hA j) (hAD j) (hb.subset (hAD j)) (hcA j) (hnA j) t f)
      atTop (𝓝 (neumannHeat W hd ho hb hc hn t f)) := by
  let a (N j : ℕ) := (extendedStep W (hA j).measurableSet (hAD j)
    ((t : ℝ) / (N + 1)) (div_pos ht (by positivity)) ^ (N + 1)) f
  let b (N : ℕ) := (neumannStep W ((t : ℝ) / (N + 1)) (div_pos ht (by positivity)) ^ (N + 1)) f
  apply OperatorLimit.tendsto_of_uniform_approximation _ _ a b (fun N => Spectral.eulerError N * ‖f‖)
  · simpa only [zero_mul] using Spectral.eulerError_tendsto.mul_const ‖f‖
  · intro N
    apply Eventually.of_forall
    intro j
    rw [norm_sub_rev]
    exact extendedHeat_uniform_euler W hd (hA j) (hAD j) (hb.subset (hAD j)) (hcA j) (hnA j) t ht N f
  · intro N
    simpa only [b, FunLike.coe_pow_eq_iterate] using neumannHeat_uniform_euler W hd ho hb hc hn t ht N f
  · intro N
    apply OperatorLimit.pow_strong_tendsto
    · intro j k
      exact OperatorLimit.powers_norm_le_one _
        (extendedStep_opNorm W (hA j).measurableSet (hAD j) _ _) k
    · intro g
      exact extendedStep_strong_tendsto W hd ho hb hc hn hA hAD hinner _ _ g

end HotSpots.InnerDomain
