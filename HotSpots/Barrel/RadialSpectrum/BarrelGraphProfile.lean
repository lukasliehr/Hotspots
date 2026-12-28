import HotSpots.Barrel.RadialSpectrum.BarrelProfileEnergy
import HotSpots.Barrel.RadialSpectrum.BarrelRadialScalarFormula
import HotSpots.Barrel.RadialSpectrum.BarrelRadialReconstruction
import HotSpots.Barrel.Angular.BarrelDenseFormProjection

/-! Actual scalar and derivative profiles on the weighted weak graph,
with compact smooth approximation and radial fixed-point identities. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {a C : ℝ≥0} (hLip : LipschitzOnWith a R D) (hbound : ∀ x ∈ D, R x ≤ C)

def graphProfileMap : graph (W.onBarrel p ho hR) →L[ℝ]
    Lp ℝ 2 ((profileBaseProbability p D R W.ennDensity).prod (beta p)) :=
  (radialScalarMap hp ho hR hpos W.measurable_ennDensity).comp (scalarMap (W.onBarrel p ho hR))

def graphProfileAMap : graph (W.onBarrel p ho hR) →L[ℝ]
    Lp (Space k) 2 ((profileBaseProbability p D R W.ennDensity).prod (beta p)) :=
  (profileAMap hp ho hR hpos W.measurable_ennDensity hLip).comp (gradientMap (W.onBarrel p ho hR))

def graphProfileBMap : graph (W.onBarrel p ho hR) →L[ℝ]
    Lp ℝ 2 ((profileBaseProbability p D R W.ennDensity).prod (beta p)) :=
  (profileBMap hp ho hR hpos W.measurable_ennDensity hbound).comp (gradientMap (W.onBarrel p ho hR))

theorem graphProfileMap_of_smooth {f : Space (k + p) → ℝ}
    (hf : HasH1Gradient (domain p D R) f (gradient f)) :
    graphProfileMap hp W ho hR hpos (ofHasH1Gradient (W.onBarrel p ho hR) hf) =ᵐ[
      (profileBaseProbability p D R W.ennDensity).prod (beta p)] smoothProfile f R :=
  radialScalarMap_of_representative hp ho hR hpos W.measurable_ennDensity _
    (scalar_ofHasH1Gradient (W.onBarrel p ho hR) hf)

theorem graphProfileAMap_of_smooth {f : Space (k + p) → ℝ}
    (hf : HasH1Gradient (domain p D R) f (gradient f)) :
    graphProfileAMap hp W ho hR hpos hLip (ofHasH1Gradient (W.onBarrel p ho hR) hf) =ᵐ[
      (profileBaseProbability p D R W.ennDensity).prod (beta p)] smoothProfileA f R :=
  profileAMap_gradient_ae hp ho hR hpos W.measurable_ennDensity hLip _
    (gradient_ofHasH1Gradient (W.onBarrel p ho hR) hf)

theorem graphProfileBMap_of_smooth {f : Space (k + p) → ℝ}
    (hf : HasH1Gradient (domain p D R) f (gradient f)) :
    graphProfileBMap hp W ho hR hpos hbound (ofHasH1Gradient (W.onBarrel p ho hR) hf) =ᵐ[
      (profileBaseProbability p D R W.ennDensity).prod (beta p)] smoothProfileB f R :=
  profileBMap_gradient_ae hp ho hR hpos W.measurable_ennDensity hbound _
    (gradient_ofHasH1Gradient (W.onBarrel p ho hR) hf)

include hpos hLip hbound in
theorem graphProfile_smooth_approximation (hd : SmoothGraphDensity (W.onBarrel p ho hR))
    (u : graph (W.onBarrel p ho hR)) :
    ∃ (f : ℕ → Space (k + p) → ℝ) (hf : ∀ n, HasH1Gradient (domain p D R) (f n) (gradient (f n))),
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
      (∀ n x, ContDiff ℝ ∞ (fun s => smoothProfile (f n) R (x, s))) ∧
      Tendsto (fun n => ofHasH1Gradient (W.onBarrel p ho hR) (hf n)) atTop (𝓝 u) ∧
      Tendsto (fun n => graphProfileMap hp W ho hR hpos (ofHasH1Gradient (W.onBarrel p ho hR) (hf n)))
        atTop (𝓝 (graphProfileMap hp W ho hR hpos u)) ∧
      Tendsto (fun n => graphProfileAMap hp W ho hR hpos hLip (ofHasH1Gradient (W.onBarrel p ho hR) (hf n)))
        atTop (𝓝 (graphProfileAMap hp W ho hR hpos hLip u)) ∧
      Tendsto (fun n => graphProfileBMap hp W ho hR hpos hbound (ofHasH1Gradient (W.onBarrel p ho hR) (hf n)))
        atTop (𝓝 (graphProfileBMap hp W ho hR hpos hbound u)) := by
  obtain ⟨f, hf, hs, ht⟩ := hd u
  exact ⟨f, hf, hs, fun n x => smoothProfile_contDiff_s hp (hs n).1 R x, ht,
    ((graphProfileMap hp W ho hR hpos).continuous.tendsto u).comp ht,
    ((graphProfileAMap hp W ho hR hpos hLip).continuous.tendsto u).comp ht,
    ((graphProfileBMap hp W ho hR hpos hbound).continuous.tendsto u).comp ht⟩

theorem radial_graph_gradient_fixed (hb : Bornology.IsBounded D)
    (hd : SmoothGraphDensity (W.onBarrel p ho hR)) (u : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u) :
    angularVectorProjection hp ho hR W.measurable_ennDensity (gradientMap (W.onBarrel p ho hR) u) =
      gradientMap (W.onBarrel p ho hR) u := by
  have he : angularDenseFormProjection hp W ho hR hb hd u = u :=
    scalarMap_injective (W.onBarrel p ho hR) (domain_open p ho hR) hu
  rw [← angularDenseFormProjection_gradient hp W ho hR hb hd, he]

theorem graphProfile_energy (hb : Bornology.IsBounded D)
    (hd : SmoothGraphDensity (W.onBarrel p ho hR)) (u : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u) :
    energy (W.onBarrel p ho hR) u u = ∫ q,
      profileEnergyDensity R (graphProfileAMap hp W ho hR hpos hLip u)
        (graphProfileBMap hp W ho hR hpos hbound u) q ∂(profileBaseProbability p D R W.ennDensity).prod (beta p) := by
  rw [energy, real_inner_self_eq_norm_sq]
  exact profileDerivative_energy_identity_of_fixed hp ho hR hpos W.measurable_ennDensity hLip hbound _
    (radial_graph_gradient_fixed hp W ho hR hb hd u hu)

end HotSpots.Barrel
