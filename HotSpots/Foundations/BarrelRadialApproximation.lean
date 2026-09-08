import HotSpots.Foundations.BarrelGraphProfile

/-! Projecting ambient compact smooth approximants gives actual radial
Sobolev approximants, with the prescribed smooth-in-radius profiles. -/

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
  (hb : Bornology.IsBounded D) (hd : SmoothGraphDensity (W.onBarrel p ho hR))

theorem graphProfileMap_projection (u : graph (W.onBarrel p ho hR)) :
    graphProfileMap hp W ho hR hpos (angularDenseFormProjection hp W ho hR hb hd u) =
      graphProfileMap hp W ho hR hpos u := by
  let F : Lp ℝ 2 (weightedVolume p D R W.ennDensity) := scalarMap (W.onBarrel p ho hR) u
  have h := congrArg (radialScalarMap hp ho hR hpos W.measurable_ennDensity)
    (radialScalarInverse_map hp ho hR hpos W.measurable_ennDensity F)
  exact h.symm.trans (radialScalarMap_inverse hp ho hR hpos W.measurable_ennDensity _)

theorem graphProfileAMap_projection (u : graph (W.onBarrel p ho hR)) :
    graphProfileAMap hp W ho hR hpos hLip (angularDenseFormProjection hp W ho hR hb hd u) =
      graphProfileAMap hp W ho hR hpos hLip u :=
  profileAMap_projection hp ho hR hpos W.measurable_ennDensity hLip _

theorem graphProfileBMap_projection (u : graph (W.onBarrel p ho hR)) :
    graphProfileBMap hp W ho hR hpos hbound (angularDenseFormProjection hp W ho hR hb hd u) =
      graphProfileBMap hp W ho hR hpos hbound u :=
  profileBMap_projection hp ho hR hpos W.measurable_ennDensity hbound _

set_option maxHeartbeats 800000 in
include hpos hLip hbound hb hd in
theorem radial_projected_approximation (u : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u) :
    ∃ (f : ℕ → Space (k + p) → ℝ) (hf : ∀ n, HasH1Gradient (domain p D R) (f n) (gradient (f n))),
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
      (∀ n x, ContDiff ℝ ∞ (fun s => smoothProfile (f n) R (x, s))) ∧
      let vs := fun n => angularDenseFormProjection hp W ho hR hb hd (ofHasH1Gradient (W.onBarrel p ho hR) (hf n))
      (∀ n, angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) (vs n)) =
        scalarMap (W.onBarrel p ho hR) (vs n)) ∧
      Tendsto vs atTop (𝓝 u) ∧
      (∀ n, graphProfileMap hp W ho hR hpos (vs n) =ᵐ[(profileBaseProbability p D R W.ennDensity).prod (beta p)]
        smoothProfile (f n) R) ∧
      (∀ n, graphProfileAMap hp W ho hR hpos hLip (vs n) =ᵐ[(profileBaseProbability p D R W.ennDensity).prod (beta p)]
        smoothProfileA (f n) R) ∧
      (∀ n, graphProfileBMap hp W ho hR hpos hbound (vs n) =ᵐ[(profileBaseProbability p D R W.ennDensity).prod (beta p)]
        smoothProfileB (f n) R) ∧
      Tendsto (fun n => graphProfileMap hp W ho hR hpos (vs n)) atTop (𝓝 (graphProfileMap hp W ho hR hpos u)) ∧
      Tendsto (fun n => graphProfileAMap hp W ho hR hpos hLip (vs n)) atTop (𝓝 (graphProfileAMap hp W ho hR hpos hLip u)) ∧
      Tendsto (fun n => graphProfileBMap hp W ho hR hpos hbound (vs n)) atTop (𝓝 (graphProfileBMap hp W ho hR hpos hbound u)) := by
  obtain ⟨f, hf, hs, ht⟩ := hd u
  have hPu : angularDenseFormProjection hp W ho hR hb hd u = u :=
    scalarMap_injective (W.onBarrel p ho hR) (domain_open p ho hR) hu
  have hvs := ((angularDenseFormProjection hp W ho hR hb hd).continuous.tendsto u).comp ht
  rw [hPu] at hvs
  refine ⟨f, hf, hs, fun n x => smoothProfile_contDiff_s hp (hs n).1 R x, ?_⟩
  refine ⟨?_, hvs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [angularDenseFormProjection_scalar]
    exact angularProjection_idempotent hp ho hR W.measurable_ennDensity _
  · intro n
    rw [graphProfileMap_projection]
    exact graphProfileMap_of_smooth hp W ho hR hpos (hf n)
  · intro n
    rw [graphProfileAMap_projection]
    exact graphProfileAMap_of_smooth hp W ho hR hpos hLip (hf n)
  · intro n
    rw [graphProfileBMap_projection]
    exact graphProfileBMap_of_smooth hp W ho hR hpos hbound (hf n)
  · exact ((graphProfileMap hp W ho hR hpos).continuous.tendsto u).comp hvs
  · exact ((graphProfileAMap hp W ho hR hpos hLip).continuous.tendsto u).comp hvs
  · exact ((graphProfileBMap hp W ho hR hpos hbound).continuous.tendsto u).comp hvs

end HotSpots.Barrel
