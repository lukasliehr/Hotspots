import HotSpots.Barrel.RadialSpectrum.BarrelGraphProfile
import HotSpots.Barrel.RadialSpectrum.BarrelProfileWeakLimit

/-! The bounded derivative profiles of every actual weighted Sobolev
function are its local distributional derivatives after radial averaging. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {a C : ℝ≥0} (hLip : LipschitzOnWith a R D) (hbound : ∀ x ∈ D, R x ≤ C)
  {rmin : ℝ} (hrmin : 0 < rmin) (hlow : ∀ x ∈ D, rmin ≤ R x)
  (hb : Bornology.IsBounded D) (hn : D.Nonempty) {ε : ℝ} (hε : 0 < ε)

include hp ho hR hbound hrmin hlow hb hn hε in
theorem graphProfile_quasiMeasurePreserving : Measure.QuasiMeasurePreserving (profileCoordinates k)
    (volume.restrict (Cylinder.slab ε 1 D)) ((profileBaseProbability p D R W.ennDensity).prod (beta p)) := by
  have h := profileSlab_quasiMeasurePreserving
    (W.profileProbabilityWeight p ho hR hrmin (fun x hx => ⟨hlow x hx, hbound x hx⟩) hb hn) hp hε
  rwa [W.profileProbabilityWeight_measure] at h

include hrmin hlow hb hn hε in
theorem graphProfile_smooth_hasWeakPartials {f : Space (k + p) → ℝ} {L : ℝ≥0}
    (hf : HasH1Gradient (domain p D R) f (gradient f)) (hs : ContDiff ℝ 1 f) (hL : LipschitzWith L f) :
    HasH1Gradient (Cylinder.slab ε 1 D)
      (fun z => graphProfileMap hp W ho hR hpos (ofHasH1Gradient (W.onBarrel p ho hR) hf) (profileCoordinates k z))
      (profileGradient (graphProfileAMap hp W ho hR hpos hLip (ofHasH1Gradient (W.onBarrel p ho hR) hf))
        (graphProfileBMap hp W ho hR hpos hbound (ofHasH1Gradient (W.onBarrel p ho hR) hf))) := by
  have hnorm : ∀ x ∈ D, ‖R x‖ ≤ (C : ℝ) := fun x hx => by
    rw [Real.norm_eq_abs, abs_of_pos (hpos x hx)]
    exact hbound x hx
  have hweak := (smoothProfile_hasWeakPartials hp ho hb hLip hnorm hs hL).restrict
    (show Cylinder.slab ε 1 D ⊆ Cylinder.domain 1 D from Cylinder.slab_mono hε.le le_rfl)
  have hm := graphProfile_quasiMeasurePreserving hp W ho hR hbound hrmin hlow hb hn hε
  have hg := hm.ae_eq (graphProfileMap_of_smooth hp W ho hR hpos hf)
  have hA := hm.ae_eq (graphProfileAMap_of_smooth hp W ho hR hpos hLip hf)
  have hB := hm.ae_eq (graphProfileBMap_of_smooth hp W ho hR hpos hbound hf)
  refine hweak.congr hg.symm ?_
  filter_upwards [hA, hB] with z hzA hzB
  simp only [Function.comp_apply] at hzA hzB
  change Cylinder.point k (smoothProfileB f R (profileCoordinates k z), smoothProfileA f R (profileCoordinates k z)) = _
  rw [← hzA, ← hzB]
  rfl

include hrmin hlow hb hn hε in
theorem graphProfile_hasWeakPartials (hd : SmoothGraphDensity (W.onBarrel p ho hR))
    (u : graph (W.onBarrel p ho hR)) :
    HasH1Gradient (Cylinder.slab ε 1 D)
      (fun z => graphProfileMap hp W ho hR hpos u (profileCoordinates k z))
      (profileGradient (graphProfileAMap hp W ho hR hpos hLip u) (graphProfileBMap hp W ho hR hpos hbound u)) := by
  obtain ⟨f, hf, hs, ht⟩ := hd u
  apply profile_hasWeakPartials_of_tendsto_measure
    (W.profileProbabilityWeight p ho hR hrmin (fun x hx => ⟨hlow x hx, hbound x hx⟩) hb hn) hp hε
    (profileBaseProbability p D R W.ennDensity) (W.profileProbabilityWeight_measure p ho hR hrmin _ hb hn)
    (((graphProfileMap hp W ho hR hpos).continuous.tendsto u).comp ht)
    (((graphProfileAMap hp W ho hR hpos hLip).continuous.tendsto u).comp ht)
    (((graphProfileBMap hp W ho hR hpos hbound).continuous.tendsto u).comp ht)
  intro n
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hs n).2 (hs n).1 (by simp)
  exact graphProfile_smooth_hasWeakPartials hp W ho hR hpos hLip hbound hrmin hlow hb hn hε
    (hf n) ((hs n).1.of_le (by simp)) hL

end HotSpots.Barrel
