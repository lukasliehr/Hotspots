import HotSpots.Assembly.ActualFiniteBaseSelection
import HotSpots.Assembly.FiniteBaseParameterSelection
import HotSpots.Wings.BoundaryHeat.WingClippingDrift

/-! An actual finite weighted base with the required strict space-time heat ratio. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff
namespace HotSpots.Wing
open Cylinder WeightedSobolev
local instance finiteAnalyticCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) :=
  wingHeatCompact n m

theorem analytic_finite_base {T δ ε : ℝ}
    (hT : 1 / 4 < T) (hTupper : T < 1 / (2 * IntervalBaseline.eigenvalue))
    (hδ : 0 < δ) (hδupper : δ < min T (1 / 4)) (hε : 0 < ε) :
    ∃ W : FiniteWeightedBase T (Real.exp (IntervalBaseline.eigenvalue * (T - δ)) - ε),
      |W.base.value - IntervalBaseline.eigenvalue| < ε := by
  let lam0 := IntervalBaseline.eigenvalue
  have hlam0 : 0 < lam0 := zero_lt_one.trans IntervalBaseline.eigenvalue_bounds.1
  have hT0 : 0 < T := by linarith
  have hsep : 2 * lam0 * T < 1 := by
    have hh := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hlam0)).mp hTupper
    nlinarith
  have hT1 : T < 1 / 2 := by
    have hh := IntervalBaseline.eigenvalue_bounds.1
    change 1 < lam0 at hh
    nlinarith
  have hδT : δ ≤ T := (hδupper.trans_le (min_le_left _ _)).le
  obtain ⟨astar, hstar, ⟨H⟩⟩ := CoreTransverse.exists_transverse_estimates
    ⟨hδ, hδupper.trans_le (min_le_right _ _)⟩ hT hT1
  obtain ⟨e, he0, helim, hheat⟩ := actual_core_wing_heat hstar hδ H hT0.le hT1.le
  obtain ⟨c0, hc0, hca0⟩ := exists_clipping_drift hstar
  let c : ℝ≥0 := ⟨c0, hc0.le⟩
  let ψ := Detector.testFunction astar δ hδ
  let β := Detector.gaussianMargin (Detector.width astar δ)
  let lambda := CoreMixed.coreValue H.core.penalty_pos.le (CoreMixed.detector_contDiff astar hδ)
    H.core.drift_gt_two.le β
  have hcompact : HasCompactSupport ψ := (Detector.testFunction_properties astar hδ).2.2.1
  have hβ : 0 < β := Detector.gaussianMargin_pos (Detector.width_conditions astar hδ).1
  have hneg : (∫ r, ψ r ∂ProbabilityTheory.gaussianReal 0 (1 / 2)) ≤ -β :=
    Detector.testFunction_gaussian astar hδ (by norm_num)
  have hlam : Tendsto lambda atTop (𝓝 lam0) :=
    (CoreMixed.core_asymptotics H.core.penalty_pos.le (CoreMixed.detector_contDiff astar hδ)
      H.core.drift_gt_two.le β hcompact hβ hneg).2
  let target := Real.exp (lam0 * (T - δ)) - ε
  let r := max 0 target
  have hr : 0 ≤ r := le_max_left _ _
  have hrhot : r < Real.exp (lam0 * (T - δ)) :=
    max_lt (Real.exp_pos _) (by dsimp [target]; linarith)
  have hcold : Real.exp (lam0 * T) * (1 / 10) < 1 := by
    have hh : lam0 * T < 1 := by linarith
    have he3 := (Real.exp_lt_exp.mpr hh).trans Real.exp_one_lt_three
    nlinarith
  have hselect := finite_dimension_selection hlam helim (half_pos hε) hsep hcold hrhot
  obtain ⟨n, hn, hnpos, hnsel, hncore, hnheat⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and ((hlam.eventually (lt_mem_nhds hlam0)).and
      (hselect.and ((actual_normalized_wing_core H (c : ℝ) hc0).and hheat)))).exists
  let W := Classical.choice (hncore hn)
  have hlength := finite_length_selection n (Q := (W.Q : ℝ)) c.coe_nonneg hnsel.2.2.1 hnsel.2.2.2
  obtain ⟨m0, hm1, hM, hlarge, hsmall, hhot⟩ := hlength.exists
  let m : ℝ≥0 := ⟨m0, zero_le_one.trans hm1⟩
  have hm : 0 < (m : ℝ) := zero_lt_one.trans_le hm1
  let A := Classical.choice (W.actual_family hm hM hlarge)
  have hest := hnheat hn W.core W.odd c c.coe_nonneg hca0 W.Q W.trace_lipschitz
    m hm1 A.phi A.profile
  let a : closure (domain n m) := ⟨hotPoint n m, hotPoint_mem hn hm1⟩
  let b := 1 / 10 + e n + heatError n c W.Q T m
  have hb : 0 ≤ b := by
    dsimp [b]
    have he := he0 n
    have hmerr := heatError_nonneg n c.coe_nonneg W.Q.coe_nonneg hT0.le m.coe_nonneg
    linarith
  let t : ℝ≥0 := ⟨T, hT0.le⟩
  let d : ℝ≥0 := ⟨δ, hδ.le⟩
  have hhot' : r < Real.exp (lambda n * ((t : ℝ) - d)) *
      heat hn hm t (continuousRestriction (closure (domain n m)) A.phi) a := by
    have hh := mul_le_mul_of_nonneg_left hest.2.1 (Real.exp_pos (lambda n * (T - δ))).le
    have ht : T.toNNReal = t := by ext; exact Real.coe_toNNReal T hT0.le
    rw [ht] at hh
    exact hhot.trans_le hh
  obtain ⟨V, hV⟩ := A.select_base (δ := d) (T := t) (by exact_mod_cast hδT) hnpos.le hnsel.2.1
    hb hsmall (fun τ hτ x hx => hest.2.2 τ (by exact_mod_cast hτ.1) (by exact_mod_cast hτ.2) x hx)
    a hr hhot' (half_pos hε)
  let V' : FiniteWeightedBase T target :=
    { V with heat_ratio := (le_max_right 0 target).trans_lt V.heat_ratio }
  refine ⟨V', ?_⟩
  have hh := (abs_sub_le V.base.value (lambda n) lam0).trans_lt (add_lt_add hV hnsel.1)
  change |V.base.value - lam0| < ε
  linarith

end HotSpots.Wing
