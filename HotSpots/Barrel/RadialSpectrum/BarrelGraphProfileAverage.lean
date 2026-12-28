import HotSpots.Barrel.RadialSpectrum.BarrelProfileAverageWeak
import HotSpots.Barrel.RadialSpectrum.BarrelGraphProfileWeak

/-! The average of the actual radial profile is an H1 base function.
Its weak gradient is the average of A, with the exact Jensen estimate. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {a C : ℝ≥0} (hLip : LipschitzOnWith a R D) (hbound : ∀ x ∈ D, R x ≤ C)
  {rmin : ℝ} (hrmin : 0 < rmin) (hlow : ∀ x ∈ D, rmin ≤ R x)
  (hb : Bornology.IsBounded D) (hn : D.Nonempty)

include hbound hrmin hlow hb hn in
theorem graphProfile_average_weak (hd : SmoothGraphDensity (W.onBarrel p ho hR))
    (u : graph (W.onBarrel p ho hR)) :
    HasH1Gradient D (ProductAverage.average (beta p) (graphProfileMap hp W ho hR hpos u))
      (ProductAverage.average (beta p) (graphProfileAMap hp W ho hR hpos hLip u)) := by
  apply profile_average_hasH1Gradient_measure
    (W.profileProbabilityWeight p ho hR hrmin (fun x hx => ⟨hlow x hx, hbound x hx⟩) hb hn) hp ho hb
    (profileBaseProbability p D R W.ennDensity) (W.profileProbabilityWeight_measure p ho hR hrmin _ hb hn)
    (Lp.memLp _) (Lp.memLp _)
  exact fun ε hε => graphProfile_hasWeakPartials hp W ho hR hpos hLip hbound hrmin hlow hb hn hε hd u

theorem graphProfile_average_jensen (u : graph (W.onBarrel p ho hR)) :
    (∫ x, ‖ProductAverage.average (beta p) (graphProfileAMap hp W ho hR hpos hLip u) x‖ ^ 2
      ∂profileBaseProbability p D R W.ennDensity) ≤
      ∫ q, ‖graphProfileAMap hp W ho hR hpos hLip u q‖ ^ 2 ∂(profileBaseProbability p D R W.ennDensity).prod (beta p) :=
  ProductAverage.average_square_bound _ _ (Lp.memLp _)

end HotSpots.Barrel
