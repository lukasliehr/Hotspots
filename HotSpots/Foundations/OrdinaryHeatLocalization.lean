import HotSpots.Foundations.NeumannQuadraticMoment
import HotSpots.Foundations.OrdinaryNeumannHeatLift

/-! The actual quadratic moment localizes ordinary Neumann heat on any bounded convex domain. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.OrdinaryHeat
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (hd : 0 < d) (hD : IsBoundedConvexDomain D)
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "W" => OrdinaryNeumann.weight D
local notation "H" => continuousNeumannHeat W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
  (OrdinaryNeumann.zero_lipschitz D) (OrdinaryNeumann.zero_convex hD) (OrdinaryNeumann.zero_density D)

def quadratic (a : Space d) : C(closure D, ℝ) := ⟨fun x => ‖x.val - a‖ ^ 2, by fun_prop⟩

theorem quadratic_input (a : Space d) : closureInput W hD.2.1 hD.2.2.1 (quadratic a) =
    scalarMap W (quadraticGraph W hD.2.1 hD.2.2.1 a) := by
  apply Lp.ext
  filter_upwards [closureInput_ae W hD.2.1 hD.2.2.1 (quadratic a),
    quadraticGraph_scalar W hD.2.1 hD.2.2.1 a,
    (W).ae_iff.mpr (ae_restrict_mem hD.2.1.measurableSet)] with z hz hq hzD
  rw [hz, hq, closureExtend_apply _ (subset_closure hzD)]
  rfl

theorem heat_quadratic_center (a : closure D) (t : ℝ≥0) :
    H t (quadratic a.val) a ≤ 2 * d * (t : ℝ) := by
  have hdiam : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ Metric.diam D := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem hD.2.2.1 hx hy
  have hrep : neumannHeat W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 t
      (scalarMap W (quadraticGraph W hD.2.1 hD.2.2.1 a.val)) =ᵐ[(W).measure]
        closureExtend (H t (quadratic a.val)) := by
    rw [← quadratic_input hD, ← continuousNeumannHeat_input]
    exact closureInput_ae W hD.2.1 hD.2.2.1 _
  have h := (neumann_quadratic_moment_continuous W hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
    (OrdinaryNeumann.zero_lipschitz D) (OrdinaryNeumann.zero_density D) hdiam hd a.property t
    (closureExtend_continuousOn _) hrep a.val a.property).2
  simpa only [closureExtend_apply _ a.property, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_add] using h

theorem heat_abs_local_bound (a : closure D) (t : ℝ≥0) (f : C(closure D, ℝ))
    {r c M : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hlocal : ∀ x, dist x.val a.val ≤ r → |f x| ≤ c) (hglobal : ∀ x, |f x| ≤ M) :
    |H t f a| ≤ c + M / r ^ 2 * (2 * d * (t : ℝ)) := by
  let Q := quadratic (D := D) a.val
  let g : C(closure D, ℝ) := ContinuousMap.const _ c + (M / r ^ 2) • Q
  have hpoint (x : closure D) : |f x| ≤ g x := by
    change |f x| ≤ c + (M / r ^ 2) * ‖x.val - a.val‖ ^ 2
    by_cases hx : dist x.val a.val ≤ r
    · exact (hlocal x hx).trans (le_add_of_nonneg_right (by positivity))
    · have hh : r ^ 2 ≤ ‖x.val - a.val‖ ^ 2 := by
        rw [← dist_eq_norm]
        exact pow_le_pow_left₀ hr.le (le_of_not_ge hx) 2
      have hh' := mul_le_mul_of_nonneg_left hh (div_nonneg hM (sq_nonneg r))
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hr).ne'] at hh'
      exact (hglobal x).trans (by linarith only [hc, hh'])
  have hup := continuousNeumannHeat_order W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
    (OrdinaryNeumann.zero_lipschitz D) (OrdinaryNeumann.zero_convex hD) (OrdinaryNeumann.zero_density D)
    t f g (fun x => (le_abs_self _).trans (hpoint x)) a
  have hlow := continuousNeumannHeat_order W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
    (OrdinaryNeumann.zero_lipschitz D) (OrdinaryNeumann.zero_convex hD) (OrdinaryNeumann.zero_density D)
    t (-f) g (fun x => (neg_le_abs _).trans (hpoint x)) a
  rw [map_neg, ContinuousMap.neg_apply] at hlow
  have hbound : H t g a ≤ c + M / r ^ 2 * (2 * d * (t : ℝ)) := by
    change H t (ContinuousMap.const _ c + (M / r ^ 2) • Q) a ≤ _
    rw [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      continuousNeumannHeat_const, ContinuousMap.const_apply]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (heat_quadratic_center hd hD a t) (by positivity))
  exact abs_le.mpr ⟨by linarith [hlow.trans hbound], hup.trans hbound⟩

end HotSpots.OrdinaryHeat
