import HotSpots.Heat.Gradient.SmoothHeatReduction
import HotSpots.Heat.Approximation.SmoothConvexPotential
import HotSpots.Wings.Confinement.CompactPositiveWeight

/-! After the domain limit at each smooth potential, the actual changing-weight
heat limit yields the same sharp bound for a convex Lipschitz potential. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem convex_potential_heat_lipschitz (hp : SmoothHeatPremise hd)
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ M) :
    ClosureLipschitz W ⟨M / Real.sqrt (2 * (t : ℝ)), by positivity⟩ M
      (neumannHeat W hd ho hb hc hn t f) := by
  obtain ⟨E, hE, hEc, hEU, happ⟩ := ConvexPotential.exists_smooth_convex_approximation hb hn hL hUc
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  let P (j : ℕ) := ConvexPotential.smooth E (hε j)
  have hs (j : ℕ) : ContDiff ℝ ∞ (P j) := (happ (ε j) (hε j)).1
  have hcP (j : ℕ) : ConvexOn ℝ univ (P j) := (happ (ε j) (hε j)).2.1
  have hLP (j : ℕ) : LipschitzWith L (P j) := (happ (ε j) (hε j)).2.2.1
  have hcont (j : ℕ) : ContinuousOn (fun x => Real.exp (-P j x)) (closure D) :=
    (Real.continuous_exp.comp (hs j).continuous.neg).continuousOn
  let V (j : ℕ) : Weight D := compactPositiveWeight ho.measurableSet hb.isCompact_closure hn
    (fun x => Real.exp (-P j x)) (hcont j) (fun x _ => Real.exp_pos _)
  have hv (j : ℕ) : ∀ᵐ x ∂volume.restrict D, ((V j).density x : ℝ) = Real.exp (-P j x) :=
    compactPositiveWeight_density _ _ _ _ _ _
  let δ (j : ℕ) : ℝ := Real.exp ((L : ℝ) * ε j) - 1
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (ConvexPotential.relative_error_tendsto L).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hclose (j : ℕ) : ∀ᵐ x ∂volume.restrict D,
      |((V j).density x : ℝ) / (W.density x : ℝ) - 1| ≤ δ j := by
    filter_upwards [hv j, hw, ae_restrict_mem ho.measurableSet] with x hx hwx hxD
    rw [hx, hwx]
    exact (happ (ε j) (hε j)).2.2.2.2 x hxD
  apply weight_heat_closure_lipschitz W hd ho hb hc hn V hδ hclose t ht f hM
  intro j
  apply smooth_potential_heat_lipschitz (V j) hd ho hb hc hn hp (hs j) (hcP j) (hLP j) (hv j) t ht
    (W.changeL2 (V j) f) hM
  have hfV : ∀ᵐ x ∂(V j).measure, ‖f x‖ ≤ M := (V j).ae_iff.mpr (W.ae_iff.mp hf)
  filter_upwards [W.changeL2_ae (V j) f, hfV] with x hx hbnd
  rwa [hx]

end HotSpots.WeightedSobolev
