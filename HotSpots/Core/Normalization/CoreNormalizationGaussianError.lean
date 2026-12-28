import HotSpots.Core.Normalization.CoreNormalizationGaussianDuhamel
import HotSpots.Core.Normalization.CoreGaussianDuhamelRate

/-! The actual residual has a vanishing Gaussian Duhamel error, uniformly in variance and normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology NNReal ContDiff
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold CoreParameter GaussianPairing

theorem exists_gaussian_duhamel_error {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1, (∫ r, ψ r ∂gaussianReal 0 v) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
        ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1,
          let V := referenceWeight D hn
          let U := scalarMap V (referencePair hD.le (hsmooth.of_le (by simp)) hb β hn u).val
          inner ℝ (cylinderDensity IntervalBaseline.length_pos (D / n) hn v)
            (Real.exp (CoreMixed.coreValue hD.le (hsmooth.of_le (by simp)) hb β n * heatTime n) •
              mixedHeat IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
                (nonempty_ball.mpr (GaussianBall.radius_pos hn)) V (heatTime n).toNNReal U - U) ≤ r n := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  have hneg0 := hneg (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hcompact
  have hMabs : ∀ x, |ψ x| ≤ M := fun x => by simpa only [Real.norm_eq_abs] using hM x
  let C := Real.exp 1 * (b - 2 + 4 * K₁ ψ β GaussianStatistics.baselineExcess b)
  have hC : 0 ≤ C := by
    have hK := K₁_nonnegative ψ β GaussianStatistics.baselineExcess hb
    dsimp only [C]
    exact mul_nonneg (Real.exp_pos 1).le (by linarith)
  let c := GaussianStatistics.concentrationRate M (uniformDeviation β GaussianStatistics.baselineExcess)
  have hc : 0 < c := GaussianStatistics.concentrationRate_pos M
    (uniformDeviation_pos hβ GaussianStatistics.baselineExcess_pos)
  refine ⟨gaussianDuhamelRate C c, gaussianDuhamelRate_tendsto hC hc, ?_⟩
  have hev := (CoreMixed.core_asymptotics hD.le hψ hb β hcompact hβ hneg0).2.eventually
    (eventually_lt_nhds (IntervalBaseline.eigenvalue_bounds.2.trans_le (min_le_right _ _)))
  filter_upwards [residual_eventual_bound hsmooth hcompact hβ hneg0 hb hD hconv, hev,
    heatTime_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with n hR he ht
  intro hn u v hv
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  apply gaussian_duhamel_upper k hD.le hψ hb β u hC (by positivity) ht he.le (hR hn u) hv0
  intro s hs
  obtain ⟨L, hL⟩ := (GaussianBall.potential_smooth (k + 1) (GaussianBall.radius (k + 1))).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : Space (k + 1)) (GaussianBall.radius (k + 1))) (isCompact_closedBall _ _)
  have hh := exceptional_neumannHeat_pairing k L (hL.mono ball_subset_closedBall) hψ hMabs hβ
    GaussianStatistics.baselineExcess_pos hneg
    (fun w hw => GaussianStatistics.excess_mean_ge_baseline hw.1 hw.2) b hv s.toNNReal
  exact hh

end HotSpots.CoreNormalization
