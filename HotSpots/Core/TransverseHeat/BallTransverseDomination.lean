import HotSpots.Core.TransverseHeat.BallHeatChebyshev
import HotSpots.Core.TransverseHeat.BallDuhamelBoundaryBound

/-! Positive ordinary ball heat transfers sublevel and radial-deficit bounds. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev
variable {n : ℕ} {R : ℝ}
  [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]
local notation "W" => OrdinaryNeumann.weight (ball (0 : Space n) R)

theorem heat_const (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) (c : ℝ) :
    heat hn hR t (ContinuousMap.const _ c) = ContinuousMap.const _ c :=
  continuousNeumannHeat_const W hn isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) (OrdinaryNeumann.zero_lipschitz _)
    (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) (OrdinaryNeumann.zero_density _) t c

theorem heat_order (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0)
    (f g : C(closure (ball (0 : Space n) R), ℝ)) (hfg : ∀ x, f x ≤ g x) :
    ∀ x, heat hn hR t f x ≤ heat hn hR t g x :=
  continuousNeumannHeat_order W hn isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) (OrdinaryNeumann.zero_lipschitz _)
    (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) (OrdinaryNeumann.zero_density _) t f g hfg

theorem sublevel_domination (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) (ht : 0 < t)
    (f : C(closure (ball (0 : Space n) R), ℝ)) {F : Space n → ℝ} (hF : Continuous F) (a c : ℝ)
    (hf : ∀ x : closure (ball (0 : Space n) R),
      f x ≤ c + ({z | F z < a}.indicator (fun _ => (1 : ℝ))) x.val) :
    ∀ x, heat hn hR t f x ≤ c + heatL2 hn hR t ht (sublevelL2 hF a) x := by
  let q := closureInput W isOpen_ball isBounded_ball f
  let k := closureInput W isOpen_ball isBounded_ball (ContinuousMap.const _ c)
  let g := sublevelL2 (R := R) hF a
  have hfg : ∀ᵐ z ∂(W).measure, q z ≤ (k + g) z := by
    filter_upwards [closureInput_ae W isOpen_ball isBounded_ball f,
      closureInput_ae W isOpen_ball isBounded_ball (ContinuousMap.const _ c),
      sublevelL2_ae (R := R) hF a, Lp.coeFn_add k g,
      (W).ae_iff.mpr (ae_restrict_mem isOpen_ball.measurableSet)] with z hq hk hg ha hz
    rw [ha, Pi.add_apply, hq, hk, hg, closureExtend_apply _ (subset_closure hz),
      closureExtend_apply _ (subset_closure hz)]
    exact hf ⟨z, subset_closure hz⟩
  have hh := heatL2_order hn hR t ht q (k + g) hfg
  intro x
  have hhx := hh x
  change heatL2 hn hR t ht (closureInput W isOpen_ball isBounded_ball f) x ≤
    heatL2 hn hR t ht (closureInput W isOpen_ball isBounded_ball (ContinuousMap.const _ c) + g) x at hhx
  rw [map_add, ContinuousMap.add_apply, heatL2_continuous_input, heatL2_continuous_input,
    heat_const, ContinuousMap.const_apply] at hhx
  exact hhx

theorem radial_deficit_domination (hn : 0 < n) (hR : 0 < R) (hRn : R ^ 2 = 4 * (n : ℝ))
    (f : C(closure (ball (0 : Space n) R), ℝ)) {a c : ℝ} (ha : 0 ≤ a)
    (hf : ∀ z, f z ≤ c + a * (R ^ 2 - ‖z.val‖ ^ 2))
    (t : ℝ≥0) (x : closure (ball (0 : Space n) R)) (hx : ‖x.val‖ = R) :
    heat hn hR t f x ≤ c + 8 * a := by
  let d : C(closure (ball (0 : Space n) R), ℝ) := ContinuousMap.const _ (R ^ 2) - normSquare
  have hh := heat_order hn hR t f (ContinuousMap.const _ c + a • d) hf x
  rw [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    heat_const, ContinuousMap.const_apply] at hh
  have hdef := heat_deficit_eight hn hR hRn t x hx
  exact hh.trans (add_le_add le_rfl (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hdef ha))

end HotSpots.OrdinaryBallHeat
