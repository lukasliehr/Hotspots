import HotSpots.Core.TransverseHeat.CoreTransverseColdHeat
import HotSpots.Core.TransverseHeat.AnalyticBoundaryDetector

/-! The actual boundary detector controls clipped core-face heat at all smaller clipping scales. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.CoreTransverse
open Cylinder WeightedSobolev CoreCold OrdinaryBallHeat

local instance detector_heat_compact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) :=
  isCompact_iff_compactSpace.mp isBounded_ball.isCompact_closure
local instance detector_heat_finite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
  ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩

theorem clipped_face_heat_sublevel {ψ : ℝ → ℝ} {D b c d : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    (hcold : ∀ x ∈ Icc (0 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      cold ψ c d y → u.value (point n (x, y)) < 1 / 10)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) (ht : 0 < t) :
    ∀ x, heat hn (GaussianBall.radius_pos hn) t (Clipping.onClosure hn (face hD hψ hb β hn u) ha) x ≤
      1 / 10 + heatL2 hn (GaussianBall.radius_pos hn) t ht
        (sublevelL2 ((CoreStatistics.component_contDiff hψ 1).continuous.comp (Clipping.vector_lipschitz ha).continuous) (c / 2)) x := by
  apply sublevel_domination
  intro y
  simp only [Function.comp_apply]
  by_cases hy : CoreStatistics.component ψ 1 (Clipping.vector a y.val) < c / 2
  · rw [indicator_of_mem (s := {z : Space n | CoreStatistics.component ψ 1 (Clipping.vector a z) < c / 2}) hy]
    exact (face_bounds hD hψ hb β hn u (Clipping.closureMap hn ha y)).2.trans (by norm_num)
  · rw [indicator_of_notMem (s := {z : Space n | CoreStatistics.component ψ 1 (Clipping.vector a z) < c / 2}) hy, add_zero]
    exact (clipped_face_cold hD hψ hb β hn u hcold ha y (Or.inr (Or.inl (le_of_not_gt hy)))).le

theorem detector_clipped_face_heat_bound {astar δ : ℝ} (hstar : 0 < astar) (hδ : 0 < δ)
    {D b : ℝ} (hD : 0 ≤ D) (hb : 2 ≤ b) (β : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD (CoreMixed.detector_contDiff astar hδ) hb β hn,
      (∀ x ∈ Icc (0 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        cold (Detector.testFunction astar δ hδ) (Detector.mixtureFloor (Detector.varianceLower δ) / 6)
          GaussianStatistics.baselineExcess y → u.value (point n (x, y)) < 1 / 10) →
      ∀ (a : ℝ) (ha : a ∈ Icc astar (3 / 4 : ℝ)), ∀ t : ℝ, δ ≤ t → t ≤ 1 / 2 →
      ∀ x : closure (GaussianBall.ouDomain n), ‖x.val‖ = 2 * Real.sqrt n →
        heat hn (GaussianBall.radius_pos hn) t.toNNReal
          (Clipping.onClosure hn (face hD (CoreMixed.detector_contDiff astar hδ) hb β hn u)
            ⟨hstar.le.trans ha.1, ha.2.trans (by norm_num)⟩) x ≤ 1 / 10 + K / n := by
  obtain ⟨K, hK, hbound⟩ := BoundaryDetector.sublevel_decay hstar hδ
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with n hbound
  intro hn u hcold a ha t ht ht1 x hx
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨hstar.le.trans ha.1, ha.2.trans (by norm_num)⟩
  have hh := clipped_face_heat_sublevel hD (CoreMixed.detector_contDiff astar hδ) hb β hn u hcold ha01
    t.toNNReal (Real.toNNReal_pos.mpr (hδ.trans_le ht)) x
  have he := hbound hn a ha t ht ht1 x hx
  have hc : (Detector.mixtureFloor (Detector.varianceLower δ) / 6) / 2 =
      Detector.mixtureFloor (Detector.varianceLower δ) / 12 := by ring
  rw [hc] at hh
  exact hh.trans (add_le_add le_rfl he)

end HotSpots.CoreTransverse
