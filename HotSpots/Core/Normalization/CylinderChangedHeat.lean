import HotSpots.Core.Normalization.CylinderHeatDerivative
import HotSpots.Heat.Approximation.WeightedStepGeometry

/-! Strong differentiation and initial convergence survive the actual change of weighted graph. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (V W : Weight (domain A B))

def changedHeatLift (f : ScalarL2 V) (t : ℝ) : mixedSpace hA ho hb hc hn W :=
  changeMixedWeight hA ho hb hc hn V W (heatCurveLift hA ho hb hc hn V f t)

def changedHeatDerivative (f : ScalarL2 V) (t : ℝ) : ScalarL2 W :=
  V.changeL2 W (heatCurveDerivative hA ho hb hc hn V f t)

theorem changedHeatLift_scalar (f : ScalarL2 V) {t : ℝ} (ht : 0 < t) :
    scalarMap W (changedHeatLift hA ho hb hc hn V W f t).val =
      V.changeL2 W (heatCurve hA ho hb hc hn V f t) := by
  change scalarMap W (changeWeight V W (heatCurveLift hA ho hb hc hn V f t).val) = _
  rw [changeWeight_scalar, heatCurveLift_scalar hA ho hb hc hn V f ht]

theorem changedHeatLift_hasDerivAt (f : ScalarL2 V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => scalarMap W (changedHeatLift hA ho hb hc hn V W f r).val)
      (changedHeatDerivative hA ho hb hc hn V W f t) t := by
  have hh := (V.changeL2 (E := ℝ) W).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (heatCurve_hasDerivAt hA ho hb hc hn V f ht)
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with r hr
  exact changedHeatLift_scalar hA ho hb hc hn V W f hr

theorem changedHeatLift_tendsto (f : ScalarL2 V) :
    Tendsto (fun t => scalarMap W (changedHeatLift hA ho hb hc hn V W f t).val)
      (𝓝[>] 0) (𝓝 (V.changeL2 W f)) := by
  have hh := (V.changeL2 (E := ℝ) W).continuous.continuousAt.tendsto.comp
    (heatCurve_tendsto_initial hA ho hb hc hn V f)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (changedHeatLift_scalar hA ho hb hc hn V W f ht).symm

end HotSpots.Cylinder
