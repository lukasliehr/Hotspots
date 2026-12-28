import HotSpots.Barrel.RadialSpectrum.BarrelRadialDensityEstimates

/-! Radial averaging as an actual weak pair on any fixed base weight,
with its exact moments under the moving base law. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel
open WeightedSobolev

theorem profileBaseProbability_absolutelyContinuous {k : ℕ} (p : ℕ) (D : Set (Space k))
    (R : Space k → ℝ) (w : Space k → ℝ≥0∞) :
    profileBaseProbability p D R w ≪ volume.restrict D :=
  (withDensity_absolutelyContinuous _ _).smul_left _

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {a C : ℝ≥0} (hLip : LipschitzOnWith a R D) (hbound : ∀ x ∈ D, R x ≤ C)
  {rmin : ℝ} (hrmin : 0 < rmin) (hlow : ∀ x ∈ D, rmin ≤ R x)
  (hb : Bornology.IsBounded D) (hn : D.Nonempty)
  (hd : SmoothGraphDensity (W.onBarrel p ho hR)) (V : Weight D)

def graphAverage (u : graph (W.onBarrel p ho hR)) : graph V :=
  ofHasH1Gradient V (graphProfile_average_weak hp W ho hR hpos hLip hbound hrmin hlow hb hn hd u)

theorem graphAverage_scalar (u : graph (W.onBarrel p ho hR)) :
    scalarMap V (graphAverage hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u) =ᵐ[V.measure]
      ProductAverage.average (beta p) (graphProfileMap hp W ho hR hpos u) :=
  scalar_ofHasH1Gradient V _

theorem graphAverage_gradient (u : graph (W.onBarrel p ho hR)) :
    gradientMap V (graphAverage hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u) =ᵐ[V.measure]
      ProductAverage.average (beta p) (graphProfileAMap hp W ho hR hpos hLip u) :=
  gradient_ofHasH1Gradient V _

theorem graphAverage_scalar_profile (u : graph (W.onBarrel p ho hR)) :
    scalarMap V (graphAverage hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u) =ᵐ[profileBaseProbability p D R W.ennDensity]
      ProductAverage.averageMap (profileBaseProbability p D R W.ennDensity) (beta p)
        (graphProfileMap hp W ho hR hpos u) :=
  ((profileBaseProbability_absolutelyContinuous p D R W.ennDensity).ae_eq
    (V.base_absolutelyContinuous.ae_eq (graphAverage_scalar hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u))).trans
      (ProductAverage.averageMap_ae _ _ _).symm

theorem graphAverage_gradient_profile (u : graph (W.onBarrel p ho hR)) :
    gradientMap V (graphAverage hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u) =ᵐ[profileBaseProbability p D R W.ennDensity]
      ProductAverage.average (beta p) (graphProfileAMap hp W ho hR hpos hLip u) :=
  (profileBaseProbability_absolutelyContinuous p D R W.ennDensity).ae_eq
    (V.base_absolutelyContinuous.ae_eq (graphAverage_gradient hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u))

theorem graphAverage_mean (u : graph (W.onBarrel p ho hR)) :
    (∫ x, scalarMap V (graphAverage hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u) x
      ∂profileBaseProbability p D R W.ennDensity) = ∫ z, scalarMap (W.onBarrel p ho hR) u z ∂(W.onBarrel p ho hR).measure := by
  letI := W.profileBaseProbability_isProbability p ho hR hrmin (fun x hx => ⟨hlow x hx, hbound x hx⟩) hb hn
  rw [integral_congr_ae (graphAverage_scalar_profile hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u),
    integral_congr_ae (ProductAverage.averageMap_ae _ _ _)]
  change (∫ x, ∫ s, graphProfileMap hp W ho hR hpos u (x, s) ∂beta p
    ∂profileBaseProbability p D R W.ennDensity) = _
  rw [← integral_prod _ ((Lp.memLp (graphProfileMap hp W ho hR hpos u)).integrable (by norm_num))]
  exact radialScalarMap_integral hp ho hR hpos W.measurable_ennDensity _

theorem graphAverage_square (u : graph (W.onBarrel p ho hR)) :
    (∫ x, scalarMap V (graphAverage hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u) x ^ 2
      ∂profileBaseProbability p D R W.ennDensity) =
      ‖ProductAverage.averageMap (profileBaseProbability p D R W.ennDensity) (beta p)
        (graphProfileMap hp W ho hR hpos u)‖ ^ 2 := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [graphAverage_scalar_profile hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u] with x hx
  simp only [hx, Real.norm_eq_abs, sq_abs]

theorem graphAverage_energy_bound (ha : (a : ℝ) < 1) (u : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u) :
    (∫ x, ‖gradientMap V (graphAverage hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u) x‖ ^ 2
      ∂profileBaseProbability p D R W.ennDensity) ≤ energy (W.onBarrel p ho hR) u u / (1 - (a : ℝ)) := by
  calc
    _ = ∫ x, ‖ProductAverage.average (beta p) (graphProfileAMap hp W ho hR hpos hLip u) x‖ ^ 2
        ∂profileBaseProbability p D R W.ennDensity :=
      integral_congr_ae ((graphAverage_gradient_profile hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u).mono
        fun x hx => congrArg (fun z => ‖z‖ ^ 2) hx)
    _ ≤ _ := (graphProfile_average_jensen hp W ho hR hpos hLip u).trans
      (graphProfile_A_energy hp W ho hR hpos hLip hb hd ha u hu)

end HotSpots.Barrel
