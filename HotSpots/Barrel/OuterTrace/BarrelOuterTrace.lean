import HotSpots.Barrel.OuterTrace.BarrelGraphRayTraceComposition
import HotSpots.Barrel.OuterTrace.BarrelGraphRayTraceBoundary

/-! The actual bounded outer trace on convex barrels, with no assumed
analytic trace or approximation premise. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

def outerTrace : graph (W.onBarrel p ho hR) →L[ℝ]
    Lp ℝ 2 (rayParameterMeasure p D R W.ennDensity) :=
  graphRayTrace hp W ho hR (fun x hx => hpositive x (subset_closure hx)) hbound
    (barrel_smoothGraphDensity W ho hR hD hconc hpositive)

theorem outerTrace_norm_sq_le (u : graph (W.onBarrel p ho hR)) :
    ‖outerTrace hp W ho hR hD hconc hpositive hbound u‖ ^ 2 ≤
      2 * ‖scalarMap (W.onBarrel p ho hR) u‖ ^ 2 +
        (8 * (C : ℝ) ^ 2 / (p : ℝ) ^ 2) *
          ∫ z, ‖fiberMap k p (gradientMap (W.onBarrel p ho hR) u z)‖ ^ 2
            ∂(W.onBarrel p ho hR).measure := by
  have hi := graphRayTraceL2_norm_sq_le hp W ho hR
    (fun x hx => hpositive x (subset_closure hx)) hbound
    (barrel_smoothGraphDensity W ho hR hD hconc hpositive) u
  have he : ‖fiberL2 (weightedVolume p D R W.ennDensity) k p
      (gradientMap (W.onBarrel p ho hR) u)‖ ^ 2 =
      ∫ z, ‖fiberMap k p (gradientMap (W.onBarrel p ho hR) u z)‖ ^ 2
        ∂(W.onBarrel p ho hR).measure := by
    rw [BoundedWeight.l2_norm_sq_integral]
    exact integral_congr_ae ((fiberL2_ae _ k p (gradientMap (W.onBarrel p ho hR) u)).mono
      fun z hz => congrArg (fun v : Space p => ‖v‖ ^ 2) hz)
  simpa only [he] using! hi

theorem outerTrace_comp (u v : graph (W.onBarrel p ho hR)) {F : ℝ → ℝ} (hF : Continuous F)
    (he : scalarMap (W.onBarrel p ho hR) v =ᵐ[(W.onBarrel p ho hR).measure]
      (fun x => F (scalarMap (W.onBarrel p ho hR) u x))) :
    outerTrace hp W ho hR hD hconc hpositive hbound v =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun y => F (outerTrace hp W ho hR hD hconc hpositive hbound u y)) :=
  graphRayTrace_comp hp W ho hR (fun x hx => hpositive x (subset_closure hx)) hbound
    (barrel_smoothGraphDensity W ho hR hD hconc hpositive) u v hF he

theorem outerTrace_nonneg (u : graph (W.onBarrel p ho hR))
    (hu : ∀ᵐ x ∂(W.onBarrel p ho hR).measure, 0 ≤ scalarMap (W.onBarrel p ho hR) u x) :
    ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity,
      0 ≤ outerTrace hp W ho hR hD hconc hpositive hbound u y :=
  graphRayTrace_nonneg hp W ho hR (fun x hx => hpositive x (subset_closure hx)) hbound
    (barrel_smoothGraphDensity W ho hR hD hconc hpositive) u hu

theorem outerTrace_zero_of_compact_support (u : graph (W.onBarrel p ho hR))
    {L : Set (Space (k + p))} (hL : IsCompact L) (hLK : L ⊆ domain p D R)
    (hzero : ∀ᵐ x ∂(W.onBarrel p ho hR).measure,
      x ∉ L → scalarMap (W.onBarrel p ho hR) u x = 0) :
    outerTrace hp W ho hR hD hconc hpositive hbound u = 0 :=
  graphRayTrace_zero_of_compact_support hp W ho hR
    (fun x hx => hpositive x (subset_closure hx)) hbound
    (barrel_smoothGraphDensity W ho hR hD hconc hpositive) u hL hLK hzero

theorem outerTrace_zero_of_supported_weak_pair {f : Space (k + p) → ℝ}
    {G : Space (k + p) → Space (k + p)} (hf : HasH1Gradient (domain p D R) f G)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ domain p D R) :
    outerTrace hp W ho hR hD hconc hpositive hbound
      (ofHasH1Gradient (W.onBarrel p ho hR) hf) = 0 :=
  graphRayTrace_zero_of_supported_weak_pair hp W ho hR
    (fun x hx => hpositive x (subset_closure hx)) hbound
    (barrel_smoothGraphDensity W ho hR hD hconc hpositive) hf hc hs

theorem outerTrace_of_continuous_rep (u : graph (W.onBarrel p ho hR))
    {f : Space (k + p) → ℝ} (hfc : ContinuousOn f (closure (domain p D R)))
    (he : scalarMap (W.onBarrel p ho hR) u =ᵐ[(W.onBarrel p ho hR).measure] f) :
    outerTrace hp W ho hR hD hconc hpositive hbound u =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun y => f ((coordinates k p).symm (y.1, R y.1 • (y.2 : Space p)))) := by
  have ht := graphRayTrace_of_continuous_rep hp W ho hR
    (fun x hx => hpositive x (subset_closure hx)) hbound
    (barrel_smoothGraphDensity W ho hR hD hconc hpositive) hpositive u hfc he
  filter_upwards [ht, rayParameter_ae_base ho W.ennDensity] with y hy hyD
  simpa only [rayAssembly_apply hyD, mul_one] using! hy

end HotSpots.Barrel
