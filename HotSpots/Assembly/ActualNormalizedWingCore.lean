import HotSpots.Wings.BoundaryHeat.AnalyticWingHeat
import HotSpots.Wings.Transport.WingFixedCoreFamilies

/-! One actual normalized core, chosen before the wing length and stiffness. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff
namespace HotSpots.Wing
open Cylinder WeightedSobolev CoreCold

variable {astar δ T : ℝ} {hstar : astar ∈ Ioo (0 : ℝ) (3 / 4)} {hδ : 0 < δ}
  (H : CoreTransverse.TransverseRealization hstar hδ T)
local notation "hD" => H.core.penalty_pos
local notation "hψ" => CoreMixed.detector_contDiff astar hδ
local notation "hb" => H.core.drift_gt_two.le
local notation "β" => Detector.gaussianMargin (Detector.width astar δ)

structure NormalizedWingCore {n : ℕ} (hn : 0 < n) (c : ℝ) (hc : 0 < c) where
  u : graph (CoreParity.probability hD hψ hb β hn)
  core : NormalizedCore (hD).le hψ hb β hn
  representative : Space (n + 1) → ℝ
  continuous : ContinuousOn representative (closure (CorePotential.core n))
  represents : scalarMap (CoreParity.probability hD hψ hb β hn) u =ᵐ[
    (CoreParity.probability hD hψ hb β hn).measure] representative
  maximum_pos : 0 < maxOn (closure (CorePotential.core n)) (fun x => |representative x|)
  value_eq : core.value = fun x => representative x /
    maxOn (closure (CorePotential.core n)) (fun x => |representative x|)
  odd : ∀ z ∈ closure (CorePotential.core n), core.value (reflection n z) = -core.value z
  Q : ℝ≥0
  trace_lipschitz : LipschitzOnWith Q (fun y => core.value (point n (4, y)))
    (closedBall (0 : Space n) (2 * Real.sqrt n))
  family : ∀ (m : ℝ) (hm : 0 < m),
    ∀ hM : (∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2),
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ hE : LipschitzWith K E,
      ConvexOn ℝ univ E ∧ ∃ he : (∀ z, E (reflection n z) = E z),
      (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
      ∃ F : ∀ ell : ℝ, graph (weight hc.le hm hM hn hE ell),
        OrientedLimit hc.le hm hM hn hE he (CoreParity.probability hD hψ hb β hn) u F ∧
        Tendsto (firstValue hc.le hm hM hn hE) atTop (𝓝 (CoreMixed.coreValue (hD).le hψ hb β n))

theorem actual_normalized_wing_core (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, Nonempty (NormalizedWingCore H hn c hc) := by
  let ψ := Detector.testFunction astar δ hδ
  have hsmooth : ContDiff ℝ ∞ ψ := (Detector.testFunction_properties astar hδ).2.1
  have hcompact : HasCompactSupport ψ := (Detector.testFunction_properties astar hδ).2.2.1
  have hβ : 0 < β := Detector.gaussianMargin_pos (Detector.width_conditions astar hδ).1
  have hneg : (∫ r, ψ r ∂ProbabilityTheory.gaussianReal 0 (1 / 2)) ≤ -β :=
    Detector.testFunction_gaussian astar hδ (by norm_num)
  filter_upwards [actual_fixed_core_wing_families hsmooth hcompact hβ hneg hb H.core.penalty_large]
    with n hncore
  intro hn
  obtain ⟨u, hnu, hu, hodd, hpos, hneg, hfamily⟩ := hncore hn
  obtain ⟨m0, hm0, hM0⟩ := exists_length (n := n) hc.le
  obtain ⟨K, E, s, hE, hV, he, hA, hP, F, hO, hLambda⟩ := hfamily hc hm0 hM0
  obtain ⟨f, Q, hmax, hcont, hrep, hLip, hq⟩ :=
    exists_fixed_core_lipschitz hc.le hm0 hM0 hn hE he hV F hO
  obtain ⟨v, hv, hvodd⟩ := full_core_normalization hD hψ hb β hn u hu hodd hpos hcont hrep hmax
  refine ⟨{ u := u
            core := v
            representative := f
            continuous := hcont
            represents := hrep
            maximum_pos := hmax
            value_eq := hv
            odd := ?_
            Q := Q
            trace_lipschitz := ?_
            family := ?_ }⟩
  · simpa only [hv] using hvodd
  · simpa only [hv] using hq
  · intro m hm hM
    obtain ⟨K, E, s, hE, hV, he, hA, hP, F, hO, hLambda⟩ := hfamily hc hm hM
    exact ⟨K, E, hE, hV, he, hP, F, hO, hLambda⟩

end HotSpots.Wing
