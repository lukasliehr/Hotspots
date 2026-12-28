import HotSpots.Barrel.RadialSpectrum.BarrelAverageGraph
import HotSpots.Barrel.RadialSpectrum.BarrelRadialPairings
import HotSpots.Barrel.RadialSpectrum.ProductAveragePairings

/-! Exact scalar norm splitting and asymptotic orthogonality for the actual
radial averages, measured in their changing base probability. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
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
local notation "gp" => graphProfileMap hp W ho hR hpos

theorem graphAverage_square_le (u : graph (W.onBarrel p ho hR)) :
    (∫ x, scalarMap V (av u) x ^ 2 ∂ν) ≤ ‖scalarMap (W.onBarrel p ho hR) u‖ ^ 2 := by
  rw [graphAverage_square]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((ProductAverage.averageMap_norm_le _ _ _).trans
      (radialScalarMap_norm_le hp ho hR hpos W.measurable_ennDensity _)) 2

theorem graphAverage_norm_split (u : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u) :
    ‖scalarMap (W.onBarrel p ho hR) u‖ ^ 2 = (∫ x, scalarMap V (av u) x ^ 2 ∂ν) +
      ‖gp u - ProductAverage.projection ν (beta p) (gp u)‖ ^ 2 := by
  rw [graphAverage_square]
  have hnorm : ‖gp u‖ = ‖scalarMap (W.onBarrel p ho hR) u‖ :=
    radialScalarMap_norm_of_radial hp ho hR hpos W.measurable_ennDensity _ hu
  have h := ProductAverage.average_norm_square_split ν (beta p) (gp u)
  rw [hnorm] at h
  exact h

theorem graphAverage_variance_bound (ha : (a : ℝ) < 1) {T : ℝ}
    (hC : (C : ℝ) ^ 2 ≤ 2 * T * p) (u : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u) :
    ‖scalarMap (W.onBarrel p ho hR) u‖ ^ 2 - (∫ x, scalarMap V (av u) x ^ 2 ∂ν) ≤
      8 * T * energy (W.onBarrel p ho hR) u u / ((p : ℝ) * (1 - (a : ℝ))) := by
  rw [graphAverage_norm_split hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u hu, add_sub_cancel_left]
  have h := graphProfile_variance_energy hp W ho hR hpos hLip hbound hb hd ha hC u hu
  rwa [← ProductAverage.remainder_norm_sq_centered] at h

theorem graphAverage_pairing (u v : graph (W.onBarrel p ho hR)) :
    (∫ x, scalarMap V (av u) x * scalarMap V (av v) x ∂ν) =
      inner ℝ (ProductAverage.averageMap ν (beta p) (gp u)) (ProductAverage.averageMap ν (beta p) (gp v)) := by
  have hu := graphAverage_scalar_profile hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u
  have hv := graphAverage_scalar_profile hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V v
  refine (integral_congr_ae (hu.mul hv)).trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => mul_comm _ _

theorem graphAverage_pairing_error (u v : graph (W.onBarrel p ho hR))
    (hu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) u) =
      scalarMap (W.onBarrel p ho hR) u)
    (hv : angularProjection hp ho hR W.measurable_ennDensity (scalarMap (W.onBarrel p ho hR) v) =
      scalarMap (W.onBarrel p ho hR) v) :
    |(∫ x, scalarMap V (av u) x * scalarMap V (av v) x ∂ν) -
      inner ℝ (scalarMap (W.onBarrel p ho hR) u) (scalarMap (W.onBarrel p ho hR) v)| ≤
      ‖gp u - ProductAverage.projection ν (beta p) (gp u)‖ *
        ‖gp v - ProductAverage.projection ν (beta p) (gp v)‖ := by
  have hi : inner ℝ (gp u) (gp v) = inner ℝ (scalarMap (W.onBarrel p ho hR) u)
      (scalarMap (W.onBarrel p ho hR) v) :=
    radialScalarMap_inner hp ho hR hpos W.measurable_ennDensity _ _ hu hv
  rw [graphAverage_pairing, ← hi]
  exact ProductAverage.average_inner_error ν (beta p) (gp u) (gp v)

end HotSpots.Barrel
