import HotSpots.Foundations.AnalyticTransverseEstimates
import HotSpots.Foundations.WingCoreEnvelope
import HotSpots.Foundations.WingHeatRates
import HotSpots.Foundations.WingClippedCoreProfile
import HotSpots.Foundations.CoreFullNormalization
import HotSpots.Foundations.ActualWingClippedProfile
import HotSpots.Foundations.WingInteriorHeatLimit

/-! The actual wing heat estimates, with dimension and length errors proved to vanish. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open Cylinder WeakTransport WeightedSobolev CoreCold
local instance analyticWingCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) := wingHeatCompact n m
local instance analyticWingFinite (n : ℕ) (m : ℝ) : IsFiniteMeasure (volume.restrict (domain n m)) := wingHeatFinite n m
local instance analyticBallCompact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) := wingBallCompact n R
local instance analyticBallFinite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) := wingBallFinite n R

variable {astar δ T : ℝ} (hstar : astar ∈ Ioo (0 : ℝ) (3 / 4)) (hδ : 0 < δ)
  (H : CoreTransverse.TransverseRealization hstar hδ T)
local notation "hD" => H.core.penalty_pos.le
local notation "hψ" => CoreMixed.detector_contDiff astar hδ
local notation "hb" => H.core.drift_gt_two.le
local notation "β" => Detector.gaussianMargin (Detector.width astar δ)

theorem actual_core_wing_heat (hT0 : 0 ≤ T) (hT1 : T ≤ 1 / 2) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
    ∀ u : NormalizedCore hD hψ hb β hn,
    ∀ hodd : (∀ z ∈ closure (CorePotential.core n), u.value (reflection n z) = -u.value z),
    ∀ (c : ℝ) (hc : 0 ≤ c) (hca : Real.exp (-2 * c) = astar),
    ∀ (Q : ℝ≥0), LipschitzOnWith Q (fun y => u.value (point n (4, y))) (closedBall 0 (2 * Real.sqrt n)) →
    ∀ (m : ℝ) (hm1 : 1 ≤ m) (F : Space (n + 1) → ℝ), ClippedCoreProfile m c Q u.value F →
      let hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
      let φ := continuousRestriction (closure (domain n m)) F
      let q := CoreTransverse.face hD hψ hb β hn u
      let a : closure (domain n m) := ⟨hotPoint n m, hotPoint_mem hn hm1⟩
      let err := clippingError n c Q m + (4 * Q * c * (2 * Real.sqrt n) + 16 * ((n : ℝ) + 1) * T) / m
      |heat hn hm T.toNNReal φ a - OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) T.toNNReal q
        ⟨0, subset_closure (mem_ball_self (GaussianBall.radius_pos hn))⟩| ≤ err ∧
      (1 - e n - err ≤ heat hn hm T.toNNReal φ a) ∧
      (∀ t : ℝ≥0, δ ≤ t → (t : ℝ) ≤ T → ∀ x : closure (domain n m), x.val ∈ frontier (domain n m) →
        |heat hn hm t φ x| ≤ 1 / 10 + e n + heatError n c Q T m) := by
  obtain ⟨K, hK, hEnv⟩ := CoreTransverse.exists_common_envelope hstar.1 hδ hD hb β
  let e := fun n : ℕ => H.error n + K / n
  have he0 : ∀ n, 0 ≤ e n := fun n => add_nonneg (H.error_nonneg n) (div_nonneg hK.le (Nat.cast_nonneg n))
  have helim : Tendsto e atTop (𝓝 0) := by
    simpa only [add_zero] using H.error_tendsto.add (tendsto_const_div_atTop_nhds_zero_nat K)
  refine ⟨e, he0, helim, ?_⟩
  filter_upwards [hEnv, H.eventual, H.core.eventual] with n hEnv hTrans hCold
  intro hn u hodd c hc hca Q hq m hm1 F hF
  dsimp only
  let hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  let φ := continuousRestriction (closure (domain n m)) F
  let q := CoreTransverse.face hD hψ hb β hn u
  let a : closure (domain n m) := ⟨hotPoint n m, hotPoint_mem hn hm1⟩
  let err := clippingError n c Q m + (4 * Q * c * (2 * Real.sqrt n) + 16 * ((n : ℝ) + 1) * T) / m
  have hFrep : ∀ x, φ x = F x.val := continuousRestriction_apply hF.continuous
  have hF1 : ∀ x, |φ x| ≤ 1 := fun x => (hFrep x).symm ▸ hF.bounded x.val x.property
  have hq1 : ∀ x, |q x| ≤ 1 := by
    intro x
    have hx := CoreTransverse.face_bounds hD hψ hb β hn u x
    exact (abs_le.mpr ⟨by linarith only [hx.1], hx.2⟩)
  have hε : 0 ≤ clippingError n c Q m := by unfold clippingError; positivity
  have hi := interior_heat_bound hn hm hm1 hc hε φ q hFrep (fun _ => rfl) hq hF1 hq1 hF.approximation T.toNNReal
  rw [Real.coe_toNNReal T hT0] at hi
  obtain ⟨hL, hhot, _, hterminal, _⟩ := (hTrans hn).2 u
  have hhotW : 1 - e n - err ≤ heat hn hm T.toNNReal φ a := by
    have hh := (abs_le.mp hi).1
    have hKe : 0 ≤ K / (n : ℝ) := by positivity
    dsimp only [e, err]
    linarith only [hh, hhot, hKe]
  refine ⟨hi, hhotW, ?_⟩
  obtain ⟨S, _, hSf, hSc, hS⟩ := hEnv hn u ((hCold hn).2 u)
  have henv : ∀ x, |φ x| ≤ S (transverseProjection x) + clippingError n c Q m := by
    intro x
    rw [hFrep]
    exact core_profile_envelope hn hD hψ hb u hm hc hε hstar.1 hca hodd S hSf hSc hF.core_eq hF.approximation x
  have hterm : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |u.value (point n (4, Clipping.vector (Real.exp (-2 * c)) y))| ≤ 1 / 10 := by
    intro y hy
    have hy' : y ∈ closure (GaussianBall.ouDomain n) := by
      change y ∈ closure (ball (0 : Space n) (2 * Real.sqrt n))
      rwa [closure_ball (0 : Space n) (ProductGaussian.core_radius_pos hn).ne']
    have ha01 : astar ∈ Icc (0 : ℝ) 1 := ⟨hstar.1.le, hstar.2.le.trans (by norm_num)⟩
    have hz := CoreTransverse.face_bounds hD hψ hb β hn u (Clipping.closureMap hn ha01 ⟨y, hy'⟩)
    have hz0 : 0 ≤ u.value (point n (4, Clipping.vector astar y)) := hz.1
    rw [hca, abs_of_nonneg hz0]
    exact hterminal ⟨y, hy'⟩
  have hS' : ∀ t : ℝ≥0, δ ≤ t → (t : ℝ) ≤ T → ∀ y : closure (GaussianBall.ouDomain n),
      ‖y.val‖ = 2 * Real.sqrt n → OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t S y ≤ 1 / 10 + K / n := by
    intro t htδ htT y hy
    simpa only [Real.toNNReal_coe] using hS (t : ℝ) htδ (htT.trans hT1) y hy
  intro t htδ htT x hx
  have hh := boundary_heat_bound hn hm hm1 hc hε hK.le φ S hFrep hq hF1 hF.approximation hterm henv hS' t htδ htT x hx
  dsimp only [heatError, e, clippingError] at *
  linarith only [hh, H.error_nonneg n]

end HotSpots.Wing
