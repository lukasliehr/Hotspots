import HotSpots.UpperBound.CompactFunctionDerivative
import HotSpots.Heat.Comparison.ScalarForcedEvolution

/-! Strong time differentiation and absolute continuity, including the initial endpoint. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.CompactFunction
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {F F' : ℝ → C(K, ℝ)} (hc : Continuous F) (hc' : Continuous F')
  (hd : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => F s x) (F' t x) t)
include hc hc' hd

theorem integral_eq_sub_pos {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, F' r) = F t - F 0 := by
  ext x
  change (ContinuousMap.evalCLM ℝ x) (∫ r in (0 : ℝ)..t, F' r) = F t x - F 0 x
  rw [← (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm (hc'.intervalIntegrable 0 t)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (((ContinuousMap.evalCLM ℝ x).continuous.comp hc).continuousOn)
    (fun r hr => hd r hr.1 x)
    (((ContinuousMap.evalCLM ℝ x).continuous.comp hc').intervalIntegrable 0 t)

theorem hasDerivAt_pos {t : ℝ} (ht : 0 < t) : HasDerivAt F (F' t) t := by
  have hh := (intervalIntegral.integral_hasDerivAt_right
    (hc'.intervalIntegrable 0 t) (hc'.stronglyMeasurableAtFilter volume (𝓝 t)) hc'.continuousAt).add_const (F 0)
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [integral_eq_sub_pos hc hc' hd hs.le, sub_add_cancel]

theorem scalar_ac_pos (L : C(K, ℝ) →L[ℝ] ℝ) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => L (F t)) 0 T := by
  have hrate : IntervalIntegrable (fun t => L (F' t)) volume 0 T :=
    (L.continuous.comp hc').intervalIntegrable 0 T
  apply HotSpots.absolutelyContinuousOnInterval_congr
    (HotSpots.scalarForcedEvolution_ac 0 (L (F 0)) hrate)
  intro t ht
  have ht0 : 0 ≤ t := ((uIcc_of_le hT) ▸ ht).1
  have hh := congrArg L (integral_eq_sub_pos hc hc' hd ht0)
  rw [← L.intervalIntegral_comp_comm (hc'.intervalIntegrable 0 t), map_sub] at hh
  simp only [HotSpots.scalarForcedEvolution, zero_mul, neg_zero, Real.exp_zero, one_mul]
  linarith

end HotSpots.CompactFunction
