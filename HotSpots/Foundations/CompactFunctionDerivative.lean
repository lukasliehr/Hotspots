import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

/-! Pointwise derivatives with jointly continuous dependence give a derivative
in the uniform norm on a compact space, by the Banach-valued fundamental theorem. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.CompactFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem hasDerivAt {F F' : ℝ → C(K, V)} (hc : Continuous F')
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (F' t x) t) (t : ℝ) :
    HasDerivAt F (F' t) t := by
  have he (s : ℝ) : (∫ r in t..s, F' r) = F s - F t := by
    ext x
    change (ContinuousMap.evalCLM ℝ x) (∫ r in t..s, F' r) = F s x - F t x
    rw [← (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm (hc.intervalIntegrable t s)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r x)
      (((ContinuousMap.evalCLM ℝ x).continuous.comp hc).intervalIntegrable t s)
  have hh := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable t t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).add_const (F t)
  have hf : (fun s => (∫ r in t..s, F' r) + F t) = F := by
    funext s
    rw [he, sub_add_cancel]
  rwa [hf] at hh

end HotSpots.CompactFunction
