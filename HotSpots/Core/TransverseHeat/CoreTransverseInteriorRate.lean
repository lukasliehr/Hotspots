import HotSpots.Core.TransverseHeat.CoreTransverseInteriorHeat
import HotSpots.Core.TransverseHeat.BallTransverseDomination
import HotSpots.Core.TransverseHeat.UniformVanishingMajorant

/-! One nonnegative error sequence for every normalized core in the interior heat estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped NNReal Topology ContDiff
namespace HotSpots.CoreTransverse
open Cylinder WeightedSobolev CoreCold CoreParameter OrdinaryBallHeat

local instance interior_rate_compact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) :=
  isCompact_iff_compactSpace.mp isBounded_ball.isCompact_closure
local instance interior_rate_finite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
  ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩

theorem interior_heat_error {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1, (∫ r, ψ r ∂gaussianReal 0 v) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D)
    {T : ℝ} (hT : 1 / 4 < T) (hT1 : T < 1 / 2) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 ≤ r n) ∧
      ∀ (n : ℕ) (hn : 0 < n) (u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn),
        1 - r n ≤ heat hn (GaussianBall.radius_pos hn) T.toNNReal
          (face hD.le (hsmooth.of_le (by simp)) hb β hn u) ⟨0, subset_closure (mem_ball_self (GaussianBall.radius_pos hn))⟩ := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  let P := fun n e => ∃ (hn : 0 < n) (u : NormalizedCore hD.le hψ hb β hn),
    e = 1 - heat hn (GaussianBall.radius_pos hn) T.toNNReal (face hD.le hψ hb β hn u)
      ⟨0, subset_closure (mem_ball_self (GaussianBall.radius_pos hn))⟩
  have hbnd : ∀ n e, P n e → e ≤ 1 := by
    intro n e he
    obtain ⟨hn, u, rfl⟩ := he
    have hh := heat_order hn (GaussianBall.radius_pos hn) T.toNNReal (ContinuousMap.const _ 0)
      (face hD.le hψ hb β hn u) (fun y => (face_bounds hD.le hψ hb β hn u y).1)
      ⟨0, subset_closure (mem_ball_self (GaussianBall.radius_pos hn))⟩
    rw [heat_const, ContinuousMap.const_apply] at hh
    linarith only [hh]
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ e, P n e → e < ε := by
    intro ε hε
    filter_upwards [interior_heat_lower hsmooth hcompact hβ hneg hb hD hconv hT hT1 ε hε] with n hn
    intro e he
    obtain ⟨hn0, u, rfl⟩ := he
    have hh := hn hn0 u
    linarith only [hh]
  obtain ⟨r, hr, hr0, hbnd⟩ := exists_uniform_vanishing_majorant P hbnd hsmall
  refine ⟨r, hr, hr0, ?_⟩
  intro n hn u
  have hh := hbnd n _ ⟨hn, u, rfl⟩
  linarith only [hh]

end HotSpots.CoreTransverse
