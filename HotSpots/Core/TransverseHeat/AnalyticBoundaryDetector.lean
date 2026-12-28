import HotSpots.Core.TransverseHeat.BoundaryOUComparison
import HotSpots.Core.TransverseHeat.DetectorUniformSmoothBounds
import HotSpots.Core.TransverseHeat.ScalarOUMixture
import HotSpots.Core.TransverseHeat.BallHeatChebyshev

/-! Actual boundary Gaussian comparison and sublevel decay for the fixed empirical detector. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal
namespace HotSpots.BoundaryDetector
open RadialProjection

local instance ballCompact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) :=
  isCompact_iff_compactSpace.mp isBounded_ball.isCompact_closure
local instance ballFinite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
  ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩

theorem test_smooth {astar δ : ℝ} (hstar : 0 < astar) (hδ : 0 < δ)
    {α : ℝ} (hα : α ∈ Icc astar (3 / 4)) : ContDiff ℝ 2 (Detector.clipped astar δ hδ α) :=
  (Detector.clipped_contDiff astar hδ (hstar.le.trans hα.1)).of_le (by decide)

def testMap {astar δ : ℝ} (hstar : 0 < astar) (hδ : 0 < δ)
    {α : ℝ} (hα : α ∈ Icc astar (3 / 4)) (n : ℕ) :
    C(closure (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))), ℝ) :=
  BoundaryEvolution.initialMap (test_smooth hstar hδ hα)

theorem comparison {astar δ : ℝ} (hstar : 0 < astar) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : α ∈ Icc astar (3 / 4))
      (t : ℝ), 0 ≤ t → t ≤ 1 / 2 →
      ∀ x : closure (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))),
        ‖x.val‖ = 2 * Real.sqrt (n : ℝ) →
        |OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t.toNNReal (testMap hstar hδ hα n) x -
          EmpiricalOU.value (Detector.clipped astar δ hδ α) t x.val| ≤ K / n := by
  obtain ⟨C, D, E, hC, hD, hE, hb⟩ := Detector.clipped_two_derivative_bounds astar hδ
  obtain ⟨M₁, M₂, hM₁, hM₂, hb₁, hb₂⟩ := profile_derivative_bounds
  let K := 9 * (2 * C + 2 * D + (20 * E + 10 * D + C * (M₁ + M₂)))
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro n hn α hα t ht ht1 x hx
  have hα01 : α ∈ Icc (0 : ℝ) 1 := ⟨hstar.le.trans hα.1, by linarith [hα.2]⟩
  obtain ⟨hφ, hf, hd, he⟩ := hb α hα01
  have hRn : (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  exact BoundaryEvolution.comparison (test_smooth hstar hδ hα) hC.le hD.le hE.le hf hd he
    (GaussianBall.radius_pos hn) hn hRn hM₁.le hM₂.le hb₁ hb₂ ht (by linarith) x hx

theorem sublevel_decay {astar δ : ℝ} (hstar : 0 < astar) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n)
      (α : ℝ) (hα : α ∈ Icc astar (3 / 4)) (t : ℝ) (ht : δ ≤ t), t ≤ 1 / 2 →
      ∀ x : closure (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))),
        ‖x.val‖ = 2 * Real.sqrt (n : ℝ) →
        OrdinaryBallHeat.heatL2 hn (GaussianBall.radius_pos hn) t.toNNReal
          (Real.toNNReal_pos.mpr (hδ.trans_le ht))
          (OrdinaryBallHeat.sublevelL2 (Empirical.average_contDiff (test_smooth hstar hδ hα)).continuous
            (Detector.mixtureFloor (Detector.varianceLower δ) / 12)) x ≤ K / n := by
  obtain ⟨K, hK, hcomp⟩ := comparison hstar hδ
  obtain ⟨C, D, E, hC, hD, hE, hb⟩ := Detector.clipped_two_derivative_bounds astar hδ
  let c := Detector.mixtureFloor (Detector.varianceLower δ) / 6
  have hc : 0 < c := div_pos (Detector.mixtureFloor_pos _) (by norm_num)
  let K' := 32 * D ^ 2 / c ^ 2
  have hK' : 0 < K' := by dsimp [K']; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * K / c)
  refine ⟨K', hK', eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hnN hn α hα t ht ht1 x hx
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have hα01 : α ∈ Icc (0 : ℝ) 1 := ⟨hstar.le.trans hα.1, by linarith [hα.2]⟩
  obtain ⟨hφ, hf, hd, he⟩ := hb α hα01
  have herror : K / (n : ℝ) ≤ c / 4 := by
    have hlarge : 4 * K / c ≤ n := hN.le.trans (by exact_mod_cast hnN)
    have hh := (div_le_iff₀ hc).mp hlarge
    apply (div_le_iff₀ hn').mpr
    nlinarith
  have htpos : 0 < t := hδ.trans_le ht
  have hxsq : ‖x.val‖ ^ 2 = 4 * (n : ℝ) := by
    rw [hx, mul_pow, Real.sq_sqrt hn'.le]
    ring
  have hpositive := ScalarOU.detector_positive hstar hδ hn hα ht x.val hxsq
  have happrox := hcomp n hn α hα t htpos.le ht1 x hx
  have hm : 3 * c / 4 ≤ OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t.toNNReal
      (testMap hstar hδ hα n) x := by
    have hh := (abs_le.mp happrox).1
    change c ≤ _ at hpositive
    linarith
  have hLip : LipschitzWith ⟨D / Real.sqrt n, by positivity⟩ (testMap hstar hδ hα n) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hh := (EmpiricalOU.lipschitz (n := n) hφ hC.le hD.le hE.le hf hd he hn (t := 0) (le_refl 0)).dist_le_mul y.val z.val
    change dist (EmpiricalOU.value _ 0 y.val) (EmpiricalOU.value _ 0 z.val) ≤
      (D / Real.sqrt n) * dist y.val z.val at hh
    change dist (Empirical.average (Detector.clipped astar δ hδ α) y.val)
      (Empirical.average (Detector.clipped astar δ hδ α) z.val) ≤ (D / Real.sqrt n) * dist y.val z.val
    simpa only [EmpiricalOU.value_zero] using hh
  have hcheb := OrdinaryBallHeat.sublevel_chebyshev hn (GaussianBall.radius_pos hn)
    t.toNNReal (Real.toNNReal_pos.mpr htpos) (Empirical.average_contDiff (test_smooth hstar hδ hα)).continuous
    (testMap hstar hδ hα n) (fun _ => rfl) hLip hc x hm
  have hc12 : c / 2 = Detector.mixtureFloor (Detector.varianceLower δ) / 12 := by dsimp [c]; ring
  rw [hc12] at hcheb
  apply hcheb.trans
  change 32 * (t.toNNReal : ℝ) * (D / Real.sqrt n) ^ 2 / c ^ 2 ≤ K' / n
  rw [Real.coe_toNNReal t htpos.le, div_pow, Real.sq_sqrt hn'.le]
  calc
    _ = t * (K' / n) := by dsimp [K']; ring
    _ ≤ K' / n := mul_le_of_le_one_left (by positivity) (by linarith)

end HotSpots.BoundaryDetector
