import HotSpots.Barrel.OuterTrace.BarrelRayEndpoint

/-! Actual ray representatives and measurable endpoints for arbitrary
original weak pairs on the convex barrels used in the construction. -/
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

include hp ho hR hpos hbound in
theorem weak_pair_ray_sections (hd : SmoothGraphDensity (W.onBarrel p ho hR))
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    ∃ T : Space k × Polar.UnitSphere p → ℝ, Measurable T ∧
      ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity, ∃ H : ℝ → ℝ,
        (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1) ∧
        H =ᵐ[beta p] (fun s => f (rayAssembly D R (s, y))) ∧
        (∀ a ∈ Ioo (0 : ℝ) 1, deriv H =ᵐ[volume.restrict (Ioo a 1)]
          (fun s => rayDerivative D R G (s, y))) ∧
        MemLp H 2 (beta p) ∧
        MemLp (fun s => rayDerivative D R G (s, y)) 2 (beta p) ∧ H 1 = T y := by
  let u := ofHasH1Gradient (W.onBarrel p ho hR) hf
  let F := graphRayMap hp W ho hR hpos u
  let B := graphRayDerivativeMap hp W ho hR hpos hbound u
  let ν := rayParameterMeasure p D R W.ennDensity
  have hmeas := rayEndpoint_aestronglyMeasurable ν hp (Lp.memLp F) (Lp.memLp B)
  let T := hmeas.mk (rayEndpoint F B)
  refine ⟨T, hmeas.measurable_mk, ?_⟩
  have hF := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := beta p)).quasiMeasurePreserving.ae_eq
      (graphRayMap_of_weak_pair hp W ho hR hpos hf))
  have hB := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := beta p)).quasiMeasurePreserving.ae_eq
      (graphRayDerivativeMap_of_weak_pair hp W ho hR hpos hbound hf))
  filter_upwards [graphRay_local_ac hp W ho hR hpos hbound hd u,
    hF, hB, hmeas.ae_eq_mk] with y hy hyF hyB hyT
  obtain ⟨H, hac, he, hdH, hH, hBy⟩ := hy
  refine ⟨H, hac, he.trans hyF, ?_, hH, hBy.ae_eq hyB, ?_⟩
  · intro a ha
    have hm : volume.restrict (Ioo a 1) ≪ beta p :=
      Measure.absolutelyContinuous_of_le_smul (beta_slab_dominated hp ha.1)
    exact (hdH a ha).trans (hm.ae_eq hyB)
  · exact (rayEndpoint_eq hp hac he hdH).symm.trans hyT

include hp ho hR hbound in
theorem convex_barrel_ray_sections (hD : IsBoundedConvexDomain D)
    (hconc : ConcaveOn ℝ (closure D) R) (hpositive : ∀ x ∈ closure D, 0 < R x)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    ∃ T : Space k × Polar.UnitSphere p → ℝ, Measurable T ∧
      ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity, ∃ H : ℝ → ℝ,
        (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1) ∧
        H =ᵐ[beta p] (fun s => f (rayAssembly D R (s, y))) ∧
        (∀ a ∈ Ioo (0 : ℝ) 1, deriv H =ᵐ[volume.restrict (Ioo a 1)]
          (fun s => rayDerivative D R G (s, y))) ∧
        MemLp H 2 (beta p) ∧
        MemLp (fun s => rayDerivative D R G (s, y)) 2 (beta p) ∧ H 1 = T y :=
  weak_pair_ray_sections hp W ho hR (fun x hx => hpositive x (subset_closure hx)) hbound
    (barrel_smoothGraphDensity W ho hR hD hconc hpositive) hf


include hp ho hR hpos hbound in
theorem weak_pair_ray_memLp {f : Space (k + p) → ℝ}
    {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    MemLp (f ∘ rayAssembly D R) 2
        ((beta p).prod (rayParameterMeasure p D R W.ennDensity)) ∧
      MemLp (rayDerivative D R G) 2
        ((beta p).prod (rayParameterMeasure p D R W.ennDensity)) :=
  ⟨(Lp.memLp (graphRayMap hp W ho hR hpos (ofHasH1Gradient (W.onBarrel p ho hR) hf))).ae_eq (graphRayMap_of_weak_pair hp W ho hR hpos hf),
    (Lp.memLp (graphRayDerivativeMap hp W ho hR hpos hbound
      (ofHasH1Gradient (W.onBarrel p ho hR) hf))).ae_eq (graphRayDerivativeMap_of_weak_pair hp W ho hR hpos hbound hf)⟩

include hp ho hR hpos in
theorem weak_pair_ray_endpoints_unique
    {f f' : Space (k + p) → ℝ} {T T' : Space k × Polar.UnitSphere p → ℝ}
    (he : f =ᵐ[(W.onBarrel p ho hR).measure] f')
    (hT : ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity, ∃ H : ℝ → ℝ,
      ContinuousOn H (Icc (1 / 2 : ℝ) 1) ∧
        H =ᵐ[beta p] (fun s => f (rayAssembly D R (s, y))) ∧ H 1 = T y)
    (hT' : ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity, ∃ H : ℝ → ℝ,
      ContinuousOn H (Icc (1 / 2 : ℝ) 1) ∧
        H =ᵐ[beta p] (fun s => f' (rayAssembly D R (s, y))) ∧ H 1 = T' y) :
    T =ᵐ[rayParameterMeasure p D R W.ennDensity] T' := by
  have hrep := (rayAssembly_preserving ho hR hp hpos W.measurable_ennDensity).quasiMeasurePreserving.ae_eq he
  exact beta_ray_endpoint_unique (rayParameterMeasure p D R W.ennDensity) hp hrep hT hT'

end HotSpots.Barrel
