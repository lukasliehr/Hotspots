import HotSpots.Barrel.OuterTrace.BarrelGraphRayTrace
import HotSpots.Sobolev.Cylinder.ShiftedGraphTruncation

/-! Continuous scalar compositions commute with the actual outer trace.
The statement applies whenever both scalar functions are actual weak pairs. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hpos : ∀ x ∈ D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)
  (hd : SmoothGraphDensity (W.onBarrel p ho hR))

theorem graphRayTrace_comp (u v : graph (W.onBarrel p ho hR)) {F : ℝ → ℝ}
    (hF : Continuous F)
    (he : scalarMap (W.onBarrel p ho hR) v =ᵐ[(W.onBarrel p ho hR).measure]
      (fun x => F (scalarMap (W.onBarrel p ho hR) u x))) :
    graphRayTrace hp W ho hR hpos hbound hd v =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun y => F (graphRayTrace hp W ho hR hpos hbound hd u y)) := by
  have hu := rayPullback_ae hp ho hR hpos W.measurable_ennDensity ℝ
    (scalarMap (W.onBarrel p ho hR) u)
  have hv := rayPullback_ae hp ho hR hpos W.measurable_ennDensity ℝ
    (scalarMap (W.onBarrel p ho hR) v)
  have hcomp := (rayAssembly_preserving ho hR hp hpos W.measurable_ennDensity).quasiMeasurePreserving.ae_eq he
  have hraw : graphRayMap hp W ho hR hpos v =ᵐ[
      (beta p).prod (rayParameterMeasure p D R W.ennDensity)]
        (fun z => F (graphRayMap hp W ho hR hpos u z)) := by
    filter_upwards [hu, hv, hcomp] with z hzu hzv hzc
    change (rayPullback hp ho hR hpos W.measurable_ennDensity ℝ)
      (scalarMap (W.onBarrel p ho hR) v) z =
        F ((rayPullback hp ho hR hpos W.measurable_ennDensity ℝ)
          (scalarMap (W.onBarrel p ho hR) u) z)
    dsimp only [Function.comp_def] at hzu hzv hzc
    exact hzv.trans (hzc.trans (congrArg F hzu.symm))
  have hs := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := rayParameterMeasure p D R W.ennDensity)
      (ν := beta p)).quasiMeasurePreserving.ae_eq hraw)
  filter_upwards [graphRay_local_ac hp W ho hR hpos hbound hd u,
    graphRay_local_ac hp W ho hR hpos hbound hd v, hs,
    graphRayTrace_ae hp W ho hR hpos hbound hd u,
    graphRayTrace_ae hp W ho hR hpos hbound hd v] with y hy hyv hys hytu hytv
  obtain ⟨H, hac, hr, hdH, _, _⟩ := hy
  obtain ⟨H', hac', hr', hdH', _, _⟩ := hyv
  have hcH : ContinuousOn H (Icc (1 / 2 : ℝ) 1) := by
    simpa only [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] using
      (hac (1 / 2) (by constructor <;> norm_num)).continuousOn
  have heH : (fun s => F (H s)) =ᵐ[beta p]
      (fun s => graphRayMap hp W ho hR hpos v (s, y)) := by
    filter_upwards [hr, hys] with s hrs hsv
    change graphRayMap hp W ho hR hpos v (s, y) =
      F (graphRayMap hp W ho hR hpos u (s, y)) at hsv
    rw [hrs]
    exact hsv.symm
  have heval := rayEndpoint_eq_of_continuous hp hac' hr' hdH'
    (hF.comp_continuousOn hcH) heH
  rw [hytv, heval, hytu, rayEndpoint_eq hp hac hr hdH]
  rfl

theorem graphRayTrace_nonneg (u : graph (W.onBarrel p ho hR))
    (hu : ∀ᵐ x ∂(W.onBarrel p ho hR).measure, 0 ≤ scalarMap (W.onBarrel p ho hR) u x) :
    ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity,
      0 ≤ graphRayTrace hp W ho hR hpos hbound hd u y := by
  have he : scalarMap (W.onBarrel p ho hR) u =ᵐ[(W.onBarrel p ho hR).measure]
      (fun x => max (scalarMap (W.onBarrel p ho hR) u x) 0) :=
    hu.mono fun x hx => (max_eq_left hx).symm
  have ht := graphRayTrace_comp hp W ho hR hpos hbound hd u u
    (continuous_id.max continuous_const) he
  filter_upwards [ht] with y hy
  rw [hy]
  exact le_max_right _ _

end HotSpots.Barrel
