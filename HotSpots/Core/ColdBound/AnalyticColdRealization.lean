import HotSpots.Core.ColdBound.CoreColdExistence

/-! Parameters and actual normalized eigenfunctions realizing the uniform cold bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ContDiff NNReal Topology
namespace HotSpots.CoreCold
open CoreParameter Cylinder

structure ColdRealization {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β c : ℝ) where
  time : ℝ
  driftParameter : ℝ
  penalty : ℝ
  time_pos : 0 < time
  drift_gt_two : 2 < driftParameter
  penalty_pos : 0 < penalty
  penalty_large : (K₁ ψ β GaussianStatistics.baselineExcess driftParameter) ^ 2 / 2 < penalty
  eventual : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
    Nonempty (NormalizedCore penalty_pos.le hψ drift_gt_two.le β hn) ∧
    ∀ u : NormalizedCore penalty_pos.le hψ drift_gt_two.le β hn,
      ∀ x ∈ Icc (0 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        cold ψ c GaussianStatistics.baselineExcess y → u.value (point n (x, y)) < 1 / 10

theorem actual_cold_realization {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β) :
    Nonempty (ColdRealization (hsmooth.of_le (by simp)) β c) := by
  obtain ⟨τ, b, D, hτ, hb, hD, hconv, hb', hD', hbound⟩ :=
    actual_cold_bound hsmooth hcompact hβ hc hneg
  have hex := normalizedCore_eventually_exists hsmooth hcompact β hb.le hD hconv
  refine ⟨⟨τ, b, D, hτ, hb, hD, hconv, ?_⟩⟩
  filter_upwards [hex, hbound] with n hnex hnbound
  exact fun hn => ⟨hnex hn, hnbound hn⟩

theorem detector_cold_realization (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (ColdRealization (CoreMixed.detector_contDiff astar hδ)
      (Detector.gaussianMargin (Detector.width astar δ))
      (Detector.mixtureFloor (Detector.varianceLower δ) / 6)) := by
  exact actual_cold_realization (Detector.testFunction_properties astar hδ).2.1
    (Detector.testFunction_properties astar hδ).2.2.1
    (Detector.gaussianMargin_pos (Detector.width_conditions astar hδ).1)
    (div_pos (Detector.mixtureFloor_pos _) (by norm_num))
    (Detector.testFunction_gaussian astar hδ (by norm_num : (1 / 2 : ℝ≥0) ∈ Icc (1 / 2) 1))

end HotSpots.CoreCold
