import HotSpots.Core.Normalization.CoreNormalizedBounds

/-! Uniform normalized-core bounds on the actual dimension tail. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff
namespace HotSpots.CoreCold
open Cylinder WeightedSobolev CoreParameter

theorem normalizedCore_eventual_bounds {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        (∀ z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
          0 ≤ u.value z ∧ u.value z ≤ 1) ∧
        LipschitzOnWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩ u.value
          (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))) ∧
        (∀ᵐ z ∂(coreWeight hD.le (hsmooth.of_le (by simp)) hb β n).measure,
          ‖gradientMap (coreWeight hD.le (hsmooth.of_le (by simp)) hb β n) u.pair.val z‖ ≤ Real.exp 1) := by
  have heig := (CoreMixed.core_asymptotics hD.le (hsmooth.of_le (by simp)) hb β hcompact hβ hneg).2
  have hbase : IntervalBaseline.eigenvalue < 2 :=
    IntervalBaseline.eigenvalue_bounds.2.trans_le (min_le_right _ _)
  filter_upwards [heig.eventually (eventually_lt_nhds hbase),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (5 * K₂ ψ β GaussianStatistics.baselineExcess b))] with n hev hN
  intro hn u
  exact ⟨normalizedCore_bounds hD.le (hsmooth.of_le (by simp)) hb β hn u,
    normalizedCore_lipschitz hsmooth hcompact β hb hD hconv hn hN hev.le u,
    normalizedCore_gradient_bound hsmooth hcompact β hb hD hconv hn hN hev.le u⟩

end HotSpots.CoreCold
