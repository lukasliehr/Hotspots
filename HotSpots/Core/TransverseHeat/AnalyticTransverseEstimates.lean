import HotSpots.Core.TransverseHeat.CoreTransverseDetectorHeat
import HotSpots.Core.TransverseHeat.CoreTransverseInteriorRate

/-! All four actual transverse estimates with one fixed detector, one fixed core parameter choice, and one vanishing error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped NNReal Topology ContDiff
namespace HotSpots.CoreTransverse
open Cylinder WeightedSobolev CoreCold CoreParameter OrdinaryBallHeat

local instance transverse_compact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) :=
  isCompact_iff_compactSpace.mp isBounded_ball.isCompact_closure
local instance transverse_finite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
  ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩

theorem clipping_power_range {a s : ℝ} (ha : a ∈ Ioo (0 : ℝ) (3 / 4)) (hs : s ∈ Icc (0 : ℝ) 1) :
    a ^ s ∈ Icc a 1 :=
  ⟨Real.self_le_rpow_of_le_one ha.1.le (ha.2.le.trans (by norm_num)) hs.2,
    Real.rpow_le_one ha.1.le (ha.2.le.trans (by norm_num)) hs.1⟩

theorem exists_small_clipping_scale : ∃ a : ℝ, a ∈ Ioo (0 : ℝ) (3 / 4) ∧
    4 * a ^ 2 < GaussianStatistics.baselineExcess / 100 := by
  let d := GaussianStatistics.baselineExcess
  have hd : 0 < d := GaussianStatistics.baselineExcess_pos
  let a := min (1 / 4 : ℝ) (Real.sqrt d / 40)
  have ha : 0 < a := lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr hd) (by norm_num))
  refine ⟨a, ⟨ha, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  have hh := pow_le_pow_left₀ ha.le (min_le_right (1 / 4 : ℝ) (Real.sqrt d / 40)) 2
  rw [div_pow, Real.sq_sqrt hd.le] at hh
  change 4 * a ^ 2 < d / 100
  nlinarith only [hh, hd]

structure TransverseRealization {astar δ : ℝ} (hstar : astar ∈ Ioo (0 : ℝ) (3 / 4))
    (hδ : 0 < δ) (T : ℝ) where
  core : ColdRealization (CoreMixed.detector_contDiff astar hδ)
    (Detector.gaussianMargin (Detector.width astar δ)) (Detector.mixtureFloor (Detector.varianceLower δ) / 6)
  error : ℕ → ℝ
  error_nonneg : ∀ n, 0 ≤ error n
  error_tendsto : Tendsto error atTop (𝓝 0)
  eventual : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
    Nonempty (NormalizedCore core.penalty_pos.le (CoreMixed.detector_contDiff astar hδ) core.drift_gt_two.le
      (Detector.gaussianMargin (Detector.width astar δ)) hn) ∧
    ∀ u : NormalizedCore core.penalty_pos.le (CoreMixed.detector_contDiff astar hδ) core.drift_gt_two.le
      (Detector.gaussianMargin (Detector.width astar δ)) hn,
      ∃ hL : LipschitzOnWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩ u.value (closure (domain 4 (GaussianBall.ouDomain n))),
        (1 - error n ≤ heat hn (GaussianBall.radius_pos hn) T.toNNReal
          (face core.penalty_pos.le (CoreMixed.detector_contDiff astar hδ) core.drift_gt_two.le _ hn u)
            ⟨0, subset_closure (mem_ball_self (GaussianBall.radius_pos hn))⟩) ∧
        (∀ (a : ℝ) (ha : a ∈ Icc astar 1), ∀ t ∈ Icc δ T,
          ∀ x : closure (GaussianBall.ouDomain n), ‖x.val‖ = 2 * Real.sqrt n →
            heat hn (GaussianBall.radius_pos hn) t.toNNReal
              (Clipping.onClosure hn (face core.penalty_pos.le (CoreMixed.detector_contDiff astar hδ) core.drift_gt_two.le _ hn u)
                ⟨hstar.1.le.trans ha.1, ha.2⟩) x ≤ 1 / 10 + error n) ∧
        (∀ x, Clipping.onClosure hn (face core.penalty_pos.le (CoreMixed.detector_contDiff astar hδ) core.drift_gt_two.le _ hn u)
          ⟨hstar.1.le, hstar.2.le.trans (by norm_num)⟩ x ≤ 1 / 10) ∧
        (∀ t ∈ Icc δ T, ∀ x : closure (GaussianBall.ouDomain n), ‖x.val‖ = 2 * Real.sqrt n →
          heat hn (GaussianBall.radius_pos hn) t.toNNReal
            (maximum core.penalty_pos.le (CoreMixed.detector_contDiff astar hδ) core.drift_gt_two.le _ hn u hL) x ≤ 1 / 10 + error n)

theorem actual_transverse_estimates {astar δ T : ℝ}
    (hstar : astar ∈ Ioo (0 : ℝ) (3 / 4)) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4))
    (hT : 1 / 4 < T) (hT1 : T < 1 / 2)
    (hsmall : 4 * astar ^ 2 < GaussianStatistics.baselineExcess / 100) :
    Nonempty (TransverseRealization hstar hδ.1 T) := by
  let C := Classical.choice (detector_cold_realization astar hδ.1)
  let ψ := Detector.testFunction astar δ hδ.1
  let β := Detector.gaussianMargin (Detector.width astar δ)
  have hsmooth : ContDiff ℝ ∞ ψ := (Detector.testFunction_properties astar hδ.1).2.1
  have hcompact : HasCompactSupport ψ := (Detector.testFunction_properties astar hδ.1).2.2.1
  have hβ : 0 < β := Detector.gaussianMargin_pos (Detector.width_conditions astar hδ.1).1
  have hneg : ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1, (∫ r, ψ r ∂gaussianReal 0 v) ≤ -β :=
    fun v hv => Detector.testFunction_gaussian astar hδ.1 hv
  obtain ⟨r, hr, hr0, hhot⟩ := interior_heat_error hsmooth hcompact hβ hneg C.drift_gt_two.le C.penalty_pos C.penalty_large hT hT1
  obtain ⟨K, hK, hdet⟩ := detector_clipped_face_heat_bound hstar.1 hδ.1 C.penalty_pos.le C.drift_gt_two.le β
  let M := K + 22
  have hM : 0 ≤ M := by dsimp [M]; linarith
  let e := fun n : ℕ => r n + M / n
  have he0 : ∀ n, 0 ≤ e n := fun n => add_nonneg (hr0 n) (div_nonneg hM (Nat.cast_nonneg _))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [add_zero] using hr.add (tendsto_const_div_atTop_nhds_zero_nat M)
  refine ⟨⟨C, e, he0, he, ?_⟩⟩
  filter_upwards [C.eventual, hdet,
    normalizedCore_eventual_bounds hsmooth hcompact hβ (hneg (1 / 2) (by norm_num)) C.drift_gt_two.le C.penalty_pos C.penalty_large]
    with n hcold hdet hU
  intro hn
  refine ⟨(hcold hn).1, ?_⟩
  intro u
  let hL := (hU hn u).2.1
  have hbound := (hcold hn).2 u
  have hfrac : M / (n : ℝ) ≤ e n := by dsimp only [e]; linarith only [hr0 n]
  have hKfrac : K / (n : ℝ) ≤ e n := (div_le_div_of_nonneg_right (by dsimp [M]; linarith) (Nat.cast_nonneg _)).trans hfrac
  have h18 : 18 / (n : ℝ) ≤ e n := (div_le_div_of_nonneg_right (by dsimp [M]; linarith) (Nat.cast_nonneg _)).trans hfrac
  have h4 : 4 / (n : ℝ) ≤ e n := (div_le_div_of_nonneg_right (by dsimp [M]; linarith) (Nat.cast_nonneg _)).trans hfrac
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · apply le_trans _ (hhot n hn u)
    have hf := div_nonneg hM (Nat.cast_nonneg n)
    dsimp only [e]
    linarith only [hf]
  · intro a ha t ht x hx
    by_cases ha3 : a ≤ 3 / 4
    · exact (hdet hn u hbound a ⟨ha.1, ha3⟩ t ht.1 (ht.2.trans hT1.le) x hx).trans (add_le_add le_rfl hKfrac)
    · exact (clipped_face_heat_large C.penalty_pos.le (CoreMixed.detector_contDiff astar hδ.1) C.drift_gt_two.le β hn u hbound
        ⟨(lt_of_not_ge ha3).le, ha.2⟩ t.toNNReal x hx).trans (add_le_add le_rfl h18)
  · apply clipped_face_terminal C.penalty_pos.le (CoreMixed.detector_contDiff astar hδ.1) C.drift_gt_two.le β hn u hbound
    exact hsmall.trans (by linarith [GaussianStatistics.baselineExcess_pos])
  · intro t ht x hx
    exact (maximum_heat_bound C.penalty_pos.le (CoreMixed.detector_contDiff astar hδ.1) C.drift_gt_two.le β hn u hbound hL t.toNNReal x hx).trans
      (add_le_add le_rfl h4)

theorem exists_transverse_estimates {δ T : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4)) (hT : 1 / 4 < T) (hT1 : T < 1 / 2) :
    ∃ (astar : ℝ) (hstar : astar ∈ Ioo (0 : ℝ) (3 / 4)),
      Nonempty (TransverseRealization hstar hδ.1 T) := by
  obtain ⟨astar, hstar, hsmall⟩ := exists_small_clipping_scale
  exact ⟨astar, hstar, actual_transverse_estimates hstar hδ hT hT1 hsmall⟩

end HotSpots.CoreTransverse
