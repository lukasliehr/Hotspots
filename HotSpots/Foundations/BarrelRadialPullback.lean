import HotSpots.Foundations.BarrelGraphProfileWeak
import HotSpots.Foundations.BarrelRadialApproximation
import HotSpots.Foundations.BarrelProfileBounds

/-! Blueprint `prop:radial-pullback-explicit`: the actual radial L2
profile, its local weak derivatives, and all three exact identities.
Smooth radial approximants are supplied by `radial_projected_approximation`.
The retained density premise is discharged on the actual convex barrels. -/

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
  (hb : Bornology.IsBounded D) (hn : D.Nonempty)

include hpos hLip hbound hrmin hlow hb hn in
theorem radial_pullback (hd : SmoothGraphDensity (W.onBarrel p ho hR))
    (u : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u) :
    ∃ (g : Lp ℝ 2 ((profileBaseProbability p D R W.ennDensity).prod (beta p)))
      (A : Lp (Space k) 2 ((profileBaseProbability p D R W.ennDensity).prod (beta p)))
      (B : Lp ℝ 2 ((profileBaseProbability p D R W.ennDensity).prod (beta p))),
      g = graphProfileMap hp W ho hR hpos u ∧
      A = graphProfileAMap hp W ho hR hpos hLip u ∧ B = graphProfileBMap hp W ho hR hpos hbound u ∧
      (∀ ε > 0, HasH1Gradient (Cylinder.slab ε 1 D) (fun z => g (profileCoordinates k z)) (profileGradient A B)) ∧
      (fun q => scalarMap (W.onBarrel p ho hR) u
        ((coordinates k p).symm (q.1.1, (R q.1.1 * q.1.2) • (q.2 : Space p)))) =ᵐ[
        ((profileBaseProbability p D R W.ennDensity).prod (beta p)).prod (Polar.sphereProbability p)] (fun q => g q.1) ∧
      ‖scalarMap (W.onBarrel p ho hR) u‖ ^ 2 = ∫ q, (g q) ^ 2 ∂(profileBaseProbability p D R W.ennDensity).prod (beta p) ∧
      (∫ z, scalarMap (W.onBarrel p ho hR) u z ∂weightedVolume p D R W.ennDensity) =
        (∫ q, g q ∂(profileBaseProbability p D R W.ennDensity).prod (beta p)) ∧
      energy (W.onBarrel p ho hR) u u = ∫ q, profileEnergyDensity R A B q
        ∂(profileBaseProbability p D R W.ennDensity).prod (beta p) := by
  refine ⟨graphProfileMap hp W ho hR hpos u, graphProfileAMap hp W ho hR hpos hLip u,
    graphProfileBMap hp W ho hR hpos hbound u, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ε hε => graphProfile_hasWeakPartials hp W ho hR hpos hLip hbound hrmin hlow hb hn hε hd u
  · exact radialScalarMap_reconstruct hp ho hR hpos W.measurable_ennDensity _ hu
  · refine (radialScalarMap_norm_square hp ho hR hpos W.measurable_ennDensity _ hu).trans ?_
    apply integral_congr_ae
    exact Eventually.of_forall fun q => by
      change ‖graphProfileMap hp W ho hR hpos u q‖ ^ 2 = (graphProfileMap hp W ho hR hpos u q) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
  · exact (radialScalarMap_integral hp ho hR hpos W.measurable_ennDensity _).symm
  · exact graphProfile_energy hp W ho hR hpos hLip hbound hb hd u hu

end HotSpots.Barrel
