import HotSpots.Barrel.RadialSpectrum.BarrelGraphProfileAverage
import HotSpots.Barrel.RadialSpectrum.BarrelGraphProfileVariance
import HotSpots.Barrel.RadialSpectrum.BarrelProfileCoercivity

/-! Radial density estimates: averaged weak derivatives,
the exact radial variance constant, and the quantitative energy bounds. -/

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
  (hb : Bornology.IsBounded D) (hd : SmoothGraphDensity (W.onBarrel p ho hR))

include hd in
theorem graphProfile_variance_integral (u : graph (W.onBarrel p ho hR)) :
    (∫ q, (graphProfileMap hp W ho hR hpos u q -
      ProductAverage.average (beta p) (graphProfileMap hp W ho hR hpos u) q.1) ^ 2
        ∂(profileBaseProbability p D R W.ennDensity).prod (beta p)) ≤
      (4 / (p : ℝ) ^ 2) * ∫ q, q.2 ^ 2 * (graphProfileBMap hp W ho hR hpos hbound u q) ^ 2
        ∂(profileBaseProbability p D R W.ennDensity).prod (beta p) := by
  rw [← ProductAverage.remainder_norm_sq_centered, ← unitRadiusMultiplier_norm_sq _ hp]
  exact graphProfile_variance hp W ho hR hpos hbound hd u

include hb hd in
theorem graphProfile_A_energy (ha : (a : ℝ) < 1) (u : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u) :
    (∫ q, ‖graphProfileAMap hp W ho hR hpos hLip u q‖ ^ 2 ∂(profileBaseProbability p D R W.ennDensity).prod (beta p)) ≤
      energy (W.onBarrel p ho hR) u u / (1 - (a : ℝ)) := by
  rw [← BoundedWeight.l2_norm_sq_integral, energy, real_inner_self_eq_norm_sq]
  have h := profileAMap_sq_le_energy hp ho hR hpos W.measurable_ennDensity hLip ha (gradientMap (W.onBarrel p ho hR) u)
  rw [radial_graph_gradient_fixed hp W ho hR hb hd u hu] at h
  exact h

include hLip hbound hb hd in
theorem graphProfile_variance_energy (ha : (a : ℝ) < 1) {T : ℝ}
    (hC : (C : ℝ) ^ 2 ≤ 2 * T * p) (u : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u) :
    (∫ q, (graphProfileMap hp W ho hR hpos u q -
      ProductAverage.average (beta p) (graphProfileMap hp W ho hR hpos u) q.1) ^ 2
        ∂(profileBaseProbability p D R W.ennDensity).prod (beta p)) ≤
      8 * T * energy (W.onBarrel p ho hR) u u / ((p : ℝ) * (1 - (a : ℝ))) := by
  rw [← ProductAverage.remainder_norm_sq_centered]
  have hB := profileBMap_sq_le_energy hp ho hR hpos W.measurable_ennDensity hLip hbound ha
    (gradientMap (W.onBarrel p ho hR) u)
  rw [radial_graph_gradient_fixed hp W ho hR hb hd u hu] at hB
  have hE : energy (W.onBarrel p ho hR) u u = ‖gradientMap (W.onBarrel p ho hR) u‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  change ‖graphProfileBMap hp W ho hR hpos hbound u‖ ^ 2 ≤
    (C : ℝ) ^ 2 * ‖gradientMap (W.onBarrel p ho hR) u‖ ^ 2 / (1 - (a : ℝ)) at hB
  rw [← hE] at hB
  have he0 := energy_nonneg (W.onBarrel p ho hR) u
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  calc
    _ ≤ (4 / (p : ℝ) ^ 2) * ‖unitRadiusMultiplier (profileBaseProbability p D R W.ennDensity) hp
        (graphProfileBMap hp W ho hR hpos hbound u)‖ ^ 2 := graphProfile_variance hp W ho hR hpos hbound hd u
    _ ≤ (4 / (p : ℝ) ^ 2) * ‖graphProfileBMap hp W ho hR hpos hbound u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (unitRadiusMultiplier_norm_le _ hp _) 2) (by positivity)
    _ ≤ (4 / (p : ℝ) ^ 2) * ((C : ℝ) ^ 2 * energy (W.onBarrel p ho hR) u u / (1 - (a : ℝ))) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ (4 / (p : ℝ) ^ 2) * ((2 * T * p) * energy (W.onBarrel p ho hR) u u / (1 - (a : ℝ))) := by
      gcongr
    _ = _ := by field_simp; ring

end HotSpots.Barrel
