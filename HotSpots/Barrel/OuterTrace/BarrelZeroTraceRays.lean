import HotSpots.Barrel.OuterTrace.BarrelOuterTrace
import HotSpots.Barrel.OuterTrace.BarrelRaySlices
import HotSpots.Barrel.OuterTrace.RayZeroEndpointCollar

/-! A zero value of the actual trace gives zero endpoints on almost every
raw ray, and therefore the quantitative shrinking-collar estimate. -/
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

local notation "V" => W.onBarrel p ho hR
local notation "νray" => rayParameterMeasure p D R W.ennDensity
local notation "Tr" => outerTrace hp W ho hR hD hconc hpositive hbound

theorem outerTrace_zero_ray_sections
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G)
    (hz : Tr (ofHasH1Gradient V hf) = 0) :
    ∀ᵐ y ∂νray, ∃ H : ℝ → ℝ,
      (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1) ∧
      H =ᵐ[beta p] (fun s => f (rayAssembly D R (s, y))) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, deriv H =ᵐ[volume.restrict (Ioo a 1)]
        (fun s => rayDerivative D R G (s, y))) ∧
      MemLp H 2 (beta p) ∧
      MemLp (fun s => rayDerivative D R G (s, y)) 2 (beta p) ∧ H 1 = 0 := by
  let u : graph V := ofHasH1Gradient V hf
  have hpos : ∀ x ∈ D, 0 < R x := fun x hx => hpositive x (subset_closure hx)
  have hd := barrel_smoothGraphDensity (p := p) W ho hR hD hconc hpositive
  have ht := graphRayTraceL2_ae hp W ho hR hpos hbound hd u
  change Tr u =ᵐ[νray] rayEndpoint (graphRayMap hp W ho hR hpos u)
    (graphRayDerivativeMap hp W ho hR hpos hbound u) at ht
  rw [hz] at ht
  have hF := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := νray) (ν := beta p)).quasiMeasurePreserving.ae_eq
      (graphRayMap_of_weak_pair hp W ho hR hpos hf))
  have hB := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := νray) (ν := beta p)).quasiMeasurePreserving.ae_eq
      (graphRayDerivativeMap_of_weak_pair hp W ho hR hpos hbound hf))
  filter_upwards [graphRay_local_ac hp W ho hR hpos hbound hd u,
    hF, hB, ht, Lp.coeFn_zero ℝ 2 νray] with y hy hyF hyB hyT hyZ
  obtain ⟨H, hac, he, hdH, hH, hBy⟩ := hy
  refine ⟨H, hac, he.trans hyF, ?_, hH, hBy.ae_eq hyB, ?_⟩
  · intro a ha
    have hm : volume.restrict (Ioo a 1) ≪ beta p :=
      Measure.absolutelyContinuous_of_le_smul (beta_slab_dominated hp ha.1)
    exact (hdH a ha).trans (hm.ae_eq hyB)
  · have he1 := rayEndpoint_eq hp hac he hdH
    exact he1.symm.trans (hyT.symm.trans hyZ)

theorem outerTrace_zero_collar
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G)
    (hz : Tr (ofHasH1Gradient V hf) = 0)
    {a : ℝ} (ha : (1 / 2 : ℝ) ≤ a) (ha1 : a < 1) :
    (∫ z, ‖f (rayAssembly D R z)‖ ^ 2 ∂((beta p).restrict (Ioo a 1)).prod νray) ≤
      betaCollarFactor p * (1 - a) ^ 2 *
        ∫ z, ‖rayDerivative D R G z‖ ^ 2 ∂((beta p).restrict (Ioo a 1)).prod νray := by
  have hpairs := weak_pair_ray_memLp hp W ho hR
    (fun x hx => hpositive x (subset_closure hx)) hbound hf
  apply ray_zero_endpoint_collar νray hp ha ha1 hpairs.1 hpairs.2
  filter_upwards [outerTrace_zero_ray_sections hp W ho hR hD hconc hpositive hbound hf hz]
    with y hy
  obtain ⟨H, hac, he, hd, _, _, hzero⟩ := hy
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, ha1⟩
  exact ⟨H, hac a ha', he, hd a ha', hzero⟩

end HotSpots.Barrel
