import HotSpots.Barrel.OuterTrace.BarrelSmoothRays
import HotSpots.Barrel.OuterTrace.BarrelRayWeakLimit
import HotSpots.Barrel.Angular.BarrelGraphDensity

/-! Unaveraged ray sections for the original weighted weak graph. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hpos : ∀ x ∈ D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

def graphRayMap : graph (W.onBarrel p ho hR) →L[ℝ]
    Lp ℝ 2 ((beta p).prod (rayParameterMeasure p D R W.ennDensity)) :=
  (rayPullback hp ho hR hpos W.measurable_ennDensity ℝ).comp
    (scalarMap (W.onBarrel p ho hR))

def graphRayDerivativeMap : graph (W.onBarrel p ho hR) →L[ℝ]
    Lp ℝ 2 ((beta p).prod (rayParameterMeasure p D R W.ennDensity)) :=
  (rayDerivativeMap hp ho hR hpos W.measurable_ennDensity hbound).comp
    (gradientMap (W.onBarrel p ho hR))

theorem graphRayMap_of_weak_pair {f : Space (k + p) → ℝ}
    {G : Space (k + p) → Space (k + p)} (hf : HasH1Gradient (domain p D R) f G) :
    graphRayMap hp W ho hR hpos (ofHasH1Gradient (W.onBarrel p ho hR) hf) =ᵐ[
      (beta p).prod (rayParameterMeasure p D R W.ennDensity)] f ∘ rayAssembly D R :=
  rayPullback_of_representative hp ho hR hpos W.measurable_ennDensity ℝ _
    (scalar_ofHasH1Gradient (W.onBarrel p ho hR) hf)

theorem graphRayDerivativeMap_of_weak_pair {f : Space (k + p) → ℝ}
    {G : Space (k + p) → Space (k + p)} (hf : HasH1Gradient (domain p D R) f G) :
    graphRayDerivativeMap hp W ho hR hpos hbound (ofHasH1Gradient (W.onBarrel p ho hR) hf) =ᵐ[
      (beta p).prod (rayParameterMeasure p D R W.ennDensity)] rayDerivative D R G := by
  have hi := rayDerivativeMap_ae hp ho hR hpos W.measurable_ennDensity hbound
    (gradientMap (W.onBarrel p ho hR) (ofHasH1Gradient (W.onBarrel p ho hR) hf))
  have he := (rayAssembly_preserving ho hR hp hpos W.measurable_ennDensity).quasiMeasurePreserving.ae_eq (gradient_ofHasH1Gradient (W.onBarrel p ho hR) hf)
  filter_upwards [hi, he] with z hz hez
  dsimp only [Function.comp_def] at hez
  change (rayDerivativeMap hp ho hR hpos W.measurable_ennDensity hbound)
    (gradientMap (W.onBarrel p ho hR) (ofHasH1Gradient (W.onBarrel p ho hR) hf)) z = _
  rw [hz]
  change interiorRadius D R z.2.1 * inner ℝ
    (fiberMap k p (gradientMap (W.onBarrel p ho hR)
      (ofHasH1Gradient (W.onBarrel p ho hR) hf) (rayAssembly D R z))) (z.2.2 : Space p) = _
  rw [hez]
  rfl

theorem graphRay_smooth_weak {f : Space (k + p) → ℝ}
    (hf : HasH1Gradient (domain p D R) f (gradient f)) (hs : ContDiff ℝ 1 f)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity,
      RealLine.HasWeakDerivative (Ioo a 1)
        (fun s => graphRayMap hp W ho hR hpos (ofHasH1Gradient (W.onBarrel p ho hR) hf) (s, y))
        (fun s => graphRayDerivativeMap hp W ho hR hpos hbound
          (ofHasH1Gradient (W.onBarrel p ho hR) hf) (s, y)) := by
  have hfsec := ray_ae_sections (rayParameterMeasure p D R W.ennDensity) hp ha.1
    (graphRayMap_of_weak_pair hp W ho hR hpos hf)
  have hgsec := ray_ae_sections (rayParameterMeasure p D R W.ennDensity) hp ha.1
    (graphRayDerivativeMap_of_weak_pair hp W ho hR hpos hbound hf)
  filter_upwards [hfsec, hgsec] with y hy hgy
  exact (smoothRay_weak_pair hs y ha.2.le).congr hy.symm hgy.symm

theorem graphRay_local_weak (hd : SmoothGraphDensity (W.onBarrel p ho hR))
    (u : graph (W.onBarrel p ho hR)) :
    ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity, ∀ a ∈ Ioo (0 : ℝ) 1,
      RealLine.HasWeakDerivative (Ioo a 1)
        (fun s => graphRayMap hp W ho hR hpos u (s, y))
        (fun s => graphRayDerivativeMap hp W ho hR hpos hbound u (s, y)) := by
  obtain ⟨f, hf, hs, ht⟩ := hd u
  exact beta_local_weak_sections_closed (rayParameterMeasure p D R W.ennDensity) hp
    (((graphRayMap hp W ho hR hpos).continuous.tendsto u).comp ht)
    (((graphRayDerivativeMap hp W ho hR hpos hbound).continuous.tendsto u).comp ht)
    (fun n a ha => graphRay_smooth_weak hp W ho hR hpos hbound (hf n)
      ((hs n).1.of_le (by simp)) ha)

theorem graphRay_local_ac (hd : SmoothGraphDensity (W.onBarrel p ho hR))
    (u : graph (W.onBarrel p ho hR)) :
    ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity, ∃ H : ℝ → ℝ,
      (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1) ∧
      H =ᵐ[beta p] (fun s => graphRayMap hp W ho hR hpos u (s, y)) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, deriv H =ᵐ[volume.restrict (Ioo a 1)]
        (fun s => graphRayDerivativeMap hp W ho hR hpos hbound u (s, y))) ∧
      MemLp H 2 (beta p) ∧
      MemLp (fun s => graphRayDerivativeMap hp W ho hR hpos hbound u (s, y)) 2 (beta p) :=
  beta_local_ac_sections (rayParameterMeasure p D R W.ennDensity) hp
    (graphRay_local_weak hp W ho hR hpos hbound hd u)

end HotSpots.Barrel
