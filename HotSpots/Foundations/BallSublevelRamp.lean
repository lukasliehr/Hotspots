import HotSpots.Foundations.BallTransverseDomination

/-! A continuous sublevel cutoff is dominated by the measurable sublevel indicator. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev
variable {n : ℕ} {R : ℝ}
  [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]
local notation "W" => OrdinaryNeumann.weight (ball (0 : Space n) R)

def sublevelRamp {F : Space n → ℝ} (hF : Continuous F) (a ε : ℝ) :
    C(closure (ball (0 : Space n) R), ℝ) :=
  ⟨fun x => max 0 (min 1 ((a - F x.val) / ε)), by fun_prop⟩

theorem sublevelRamp_nonneg {F : Space n → ℝ} (hF : Continuous F) (a ε : ℝ) (x) :
    0 ≤ sublevelRamp (R := R) hF a ε x := le_max_left _ _

theorem sublevelRamp_le_one {F : Space n → ℝ} (hF : Continuous F) (a ε : ℝ) (x) :
    sublevelRamp (R := R) hF a ε x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem sublevelRamp_eq_one {F : Space n → ℝ} (hF : Continuous F) {a ε : ℝ}
    (hε : 0 < ε) (x : closure (ball (0 : Space n) R)) (hx : F x.val ≤ a - ε) :
    sublevelRamp hF a ε x = 1 := by
  change max 0 (min 1 ((a - F x.val) / ε)) = 1
  have h : 1 ≤ (a - F x.val) / ε := (le_div_iff₀ hε).mpr (by linarith)
  rw [min_eq_left h]
  norm_num

theorem sublevelRamp_le_indicator {F : Space n → ℝ} (hF : Continuous F) {a ε : ℝ}
    (hε : 0 < ε) (x : closure (ball (0 : Space n) R)) :
    sublevelRamp hF a ε x ≤ ({z | F z < a}.indicator (fun _ => (1 : ℝ))) x.val := by
  by_cases hx : F x.val < a
  · rw [indicator_of_mem (s := {z | F z < a}) hx]
    exact sublevelRamp_le_one hF a ε x
  · rw [indicator_of_notMem (s := {z | F z < a}) hx]
    change max 0 (min 1 ((a - F x.val) / ε)) ≤ 0
    exact max_le le_rfl ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))

theorem heat_sublevelRamp_le (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) (ht : 0 < t)
    {F : Space n → ℝ} (hF : Continuous F) {a ε : ℝ} (hε : 0 < ε) (x) :
    heat hn hR t (sublevelRamp hF a ε) x ≤ heatL2 hn hR t ht (sublevelL2 hF a) x := by
  have h := heatL2_order hn hR t ht
    (closureInput W isOpen_ball isBounded_ball (sublevelRamp hF a ε)) (sublevelL2 hF a) (by
      filter_upwards [closureInput_ae W isOpen_ball isBounded_ball (sublevelRamp hF a ε),
        sublevelL2_ae (R := R) hF a, (W).ae_iff.mpr (ae_restrict_mem isOpen_ball.measurableSet)] with z hz hs hzD
      rw [hz, hs, closureExtend_apply _ (subset_closure hzD)]
      exact sublevelRamp_le_indicator hF hε ⟨z, subset_closure hzD⟩) x
  rwa [heatL2_continuous_input] at h

end HotSpots.OrdinaryBallHeat
