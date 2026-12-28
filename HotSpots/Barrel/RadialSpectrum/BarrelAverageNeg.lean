import HotSpots.Barrel.RadialSpectrum.BarrelAverageGraph

/-! Actual averaging commutes with the sign choice in the fixed base graph. -/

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
  (hd : SmoothGraphDensity (W.onBarrel p ho hR)) (V : Weight D)

local notation "av" => graphAverage hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V
local notation "ν" => profileBaseProbability p D R W.ennDensity

theorem graphAverage_scalar_neg (u : graph (W.onBarrel p ho hR)) :
    scalarMap V (av (-u)) = -scalarMap V (av u) := by
  have habs : V.measure ≪ ν := by
    rw [← W.profileProbabilityWeight_measure p ho hR hrmin (fun x hx => ⟨hlow x hx, hbound x hx⟩) hb hn]
    exact V.absolutelyContinuous.trans (BoundedWeight.base_absolutelyContinuous _)
  let P := (ProductAverage.averageMap ν (beta p)).comp (graphProfileMap hp W ho hR hpos)
  have hu := graphAverage_scalar_profile hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u
  have hm := graphAverage_scalar_profile hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V (-u)
  change scalarMap V (av (-u)) =ᵐ[ν] P (-u) at hm
  change scalarMap V (av u) =ᵐ[ν] P u at hu
  rw [map_neg] at hm
  apply Lp.ext
  exact (habs.ae_eq (hm.trans ((Lp.coeFn_neg (P u)).trans (hu.neg).symm))).trans
    (Lp.coeFn_neg (scalarMap V (av u))).symm

end HotSpots.Barrel
