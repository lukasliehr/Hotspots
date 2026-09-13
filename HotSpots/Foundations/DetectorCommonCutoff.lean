import HotSpots.Foundations.EmpiricalClippingParameter
import HotSpots.Foundations.BoundaryDetectorMargin
import HotSpots.Foundations.BallSublevelRamp

/-! One continuous cutoff controls every small clipping parameter, with boundary heat O(1/n). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal
namespace HotSpots.Detector
open WeightedSobolev OrdinaryBallHeat
local instance cutoffCompact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) :=
  isCompact_iff_compactSpace.mp isBounded_ball.isCompact_closure
local instance cutoffFinite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
  ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩

theorem common_cutoff {astar δ : ℝ} (hstar : 0 < astar) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∃ cutoff : ∀ n : ℕ, C(closure (GaussianBall.ouDomain n), ℝ),
      (∀ n x, 0 ≤ cutoff n x) ∧
      (∀ (n : ℕ) (hn : 0 < n) (a : ℝ), a ∈ Icc astar (3 / 4 : ℝ) →
        ∀ x : closure (GaussianBall.ouDomain n),
          Empirical.average (testFunction astar δ hδ) (Clipping.vector a x.val) <
            mixtureFloor (varianceLower δ) / 12 → 1 ≤ cutoff n x) ∧
      (∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (t : ℝ), δ ≤ t → t ≤ 1 / 2 →
        ∀ x : closure (GaussianBall.ouDomain n), ‖x.val‖ = 2 * Real.sqrt n →
          heat hn (GaussianBall.radius_pos hn) t.toNNReal (cutoff n) x ≤ K / n) := by
  classical
  let c := mixtureFloor (varianceLower δ)
  have hc : 0 < c := mixtureFloor_pos _
  let ε := c / 120
  have hε : 0 < ε := div_pos hc (by norm_num)
  obtain ⟨D, hD, hbD⟩ := test_derivative_bound astar hδ
  obtain ⟨s, hs, hcover⟩ := finite_parameter_cover (astar := astar) (div_pos hε (by positivity : 0 < 2 * D))
  let J := {a : ℝ // a ∈ s}
  let hα (j : J) : j.val ∈ Icc astar (3 / 4 : ℝ) := hs j.val j.property
  let hF (n : ℕ) (j : J) := (Empirical.average_contDiff (n := n) (BoundaryDetector.test_smooth hstar hδ (hα j))).continuous
  let cutoff (n : ℕ) : C(closure (GaussianBall.ouDomain n), ℝ) :=
    ∑ j : J, sublevelRamp (hF n j) (c / 10) ε
  have hnonneg : ∀ n x, 0 ≤ cutoff n x := by
    intro n x
    simp only [cutoff, ContinuousMap.sum_apply]
    exact Finset.sum_nonneg fun j _ => sublevelRamp_nonneg (hF n j) (c / 10) ε x
  obtain ⟨K, hK, hbound⟩ := BoundaryDetector.sublevel_decay_margin hstar hδ
  refine ⟨(Fintype.card J + 1) * K, by positivity, cutoff, hnonneg, ?_, ?_⟩
  · intro n hn a ha x hx
    obtain ⟨b, hb, hab⟩ := hcover a ha
    let j : J := ⟨b, hb⟩
    have hnorm : ‖x.val‖ ≤ 2 * Real.sqrt n := by
      simpa only [mem_closedBall, dist_zero_right, GaussianBall.radius] using
        (closure_ball 0 (GaussianBall.radius_pos hn).ne').subset x.property
    have hd := Empirical.clipped_parameter_bound hn
      ((testFunction_properties astar hδ).2.1.of_le (by simp)) hD.le hbD a b hnorm
    have hd' : |Empirical.average (testFunction astar δ hδ) (Clipping.vector a x.val) -
        Empirical.average (testFunction astar δ hδ) (Clipping.vector b x.val)| < ε := by
      apply hd.trans_lt
      have hh := mul_lt_mul_of_pos_left hab (by positivity : 0 < 2 * D)
      rwa [mul_div_cancel₀ _ (by positivity : 2 * D ≠ 0)] at hh
    have hj : sublevelRamp (hF n j) (c / 10) ε x = 1 := by
      apply sublevelRamp_eq_one (hF n j) hε
      change Empirical.average (testFunction astar δ hδ) (Clipping.vector b x.val) ≤ c / 10 - ε
      dsimp only [ε]
      change _ < c / 12 at hx
      have hh := (abs_lt.mp hd').1
      dsimp only [ε] at hh
      linarith
    rw [← hj]
    change sublevelRamp (hF n j) (c / 10) ε x ≤ (∑ j : J, sublevelRamp (hF n j) (c / 10) ε) x
    rw [ContinuousMap.sum_apply]
    exact Finset.single_le_sum (fun i _ => sublevelRamp_nonneg (hF n i) (c / 10) ε x) (Finset.mem_univ j)
  · filter_upwards [hbound] with n hnB
    intro hn t ht ht1 x hx
    have hj (j : J) : heat hn (GaussianBall.radius_pos hn) t.toNNReal
        (sublevelRamp (hF n j) (c / 10) ε) x ≤ K / n :=
      (heat_sublevelRamp_le hn (GaussianBall.radius_pos hn) t.toNNReal
        (Real.toNNReal_pos.mpr (hδ.trans_le ht)) (hF n j) hε x).trans
          (hnB hn j.val (hα j) t ht ht1 x hx)
    change heat hn (GaussianBall.radius_pos hn) t.toNNReal (∑ j : J, sublevelRamp (hF n j) (c / 10) ε) x ≤ _
    rw [map_sum, ContinuousMap.sum_apply]
    calc
      _ ≤ ∑ _j : J, K / (n : ℝ) := Finset.sum_le_sum fun j _ => hj j
      _ = Fintype.card J * (K / (n : ℝ)) := by simp
      _ ≤ (Fintype.card J + 1) * K / (n : ℝ) := by
        have hfrac : 0 ≤ K / (n : ℝ) := div_nonneg hK.le (Nat.cast_nonneg n)
        rw [add_mul, add_div, one_mul, mul_div_assoc]
        exact le_add_of_nonneg_right hfrac

end HotSpots.Detector
