import HotSpots.Barrel.RadialSpectrum.BarrelProfileVariance
import HotSpots.Barrel.RadialSpectrum.BarrelGraphProfile

/-! The exact 4/p^2 radial variance bound for every actual Sobolev
profile, obtained from compact smooth approximation in the weak graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

theorem graphProfile_variance_smooth {f : Space (k + p) → ℝ}
    (hf : HasH1Gradient (domain p D R) f (gradient f)) (hs : ContDiff ℝ ∞ f) :
    let u := ofHasH1Gradient (W.onBarrel p ho hR) hf
    ‖graphProfileMap hp W ho hR hpos u - ProductAverage.projection (profileBaseProbability p D R W.ennDensity)
      (beta p) (graphProfileMap hp W ho hR hpos u)‖ ^ 2 ≤
      (4 / (p : ℝ) ^ 2) * ‖unitRadiusMultiplier (profileBaseProbability p D R W.ennDensity) hp
        (graphProfileBMap hp W ho hR hpos hbound u)‖ ^ 2 := by
  dsimp only
  exact profile_variance_of_smooth_sections (profileBaseProbability p D R W.ennDensity) hp _ _
    (graphProfileMap_of_smooth hp W ho hR hpos hf) (graphProfileBMap_of_smooth hp W ho hR hpos hbound hf)
    (fun x => (smoothProfile_contDiff_s hp hs R x).of_le (by simp))
    (fun x s => smoothProfile_hasDerivAt_s hp (hs.of_le (by simp)) R x s)

theorem graphProfile_variance (hd : SmoothGraphDensity (W.onBarrel p ho hR))
    (u : graph (W.onBarrel p ho hR)) :
    ‖graphProfileMap hp W ho hR hpos u - ProductAverage.projection (profileBaseProbability p D R W.ennDensity)
      (beta p) (graphProfileMap hp W ho hR hpos u)‖ ^ 2 ≤
      (4 / (p : ℝ) ^ 2) * ‖unitRadiusMultiplier (profileBaseProbability p D R W.ennDensity) hp
        (graphProfileBMap hp W ho hR hpos hbound u)‖ ^ 2 := by
  obtain ⟨f, hf, hs, ht⟩ := hd u
  apply profile_variance_of_tendsto (profileBaseProbability p D R W.ennDensity) hp
    (((graphProfileMap hp W ho hR hpos).continuous.tendsto u).comp ht)
    (((graphProfileBMap hp W ho hR hpos hbound).continuous.tendsto u).comp ht)
  exact fun n => graphProfile_variance_smooth hp W ho hR hpos hbound (hf n) (hs n).1

end HotSpots.Barrel
