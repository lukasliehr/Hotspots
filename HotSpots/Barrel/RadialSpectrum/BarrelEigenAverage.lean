import HotSpots.Barrel.RadialSpectrum.BarrelAverageMoments
import HotSpots.Core.SpectralGap.WeightedGraphMean
import HotSpots.Core.SpectralGap.WeightedEigenEnergy

/-! Every unit radial eigenfunction supplies the exact estimates used by
the spectral reduction; the pairing bound holds without orthogonality. -/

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
local notation "B" => W.onBarrel p ho hR
local notation "gp" => graphProfileMap hp W ho hR hpos

theorem graphAverage_unit_estimates (ha : (a : ℝ) < 1) {T lam : ℝ}
    (hC : (C : ℝ) ^ 2 ≤ 2 * T * p) (hlam : lam ≠ 0) (u : graph B)
    (hu : IsFormEigenfunction B lam u) (hunit : ‖scalarMap B u‖ = 1)
    (hrad : angularProjection hp ho hR W.measurable_ennDensity (scalarMap B u) = scalarMap B u) :
    (∫ x, scalarMap V (av u) x ∂ν) = 0 ∧
    (∫ x, scalarMap V (av u) x ^ 2 ∂ν) ≤ 1 ∧
    1 - (∫ x, scalarMap V (av u) x ^ 2 ∂ν) ≤ (8 * T / ((p : ℝ) * (1 - (a : ℝ)))) * lam ∧
    (∫ x, ‖gradientMap V (av u) x‖ ^ 2 ∂ν) ≤ (1 / (1 - (a : ℝ))) * lam := by
  have hE : energy B u u = lam := by simpa only [hunit, one_pow, mul_one] using form_eigen_energy B hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmean : (∫ z, scalarMap B u z ∂(B).measure) = 0 := by
      let := bounded_domain_finite (domain_bounded p hb hR)
      letI : IsProbabilityMeasure (B).measure :=
        (inferInstance : IsProbabilityMeasure (weightedVolume p D R W.ennDensity))
      rw [← meanMap_probability]
      exact form_eigen_mean_zero B hlam hu
    exact (graphAverage_mean hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u).trans hmean
  · simpa only [hunit, one_pow] using graphAverage_square_le hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u
  · have h := graphAverage_variance_bound hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V ha hC u hrad
    rw [hunit, one_pow, hE] at h
    exact h.trans_eq (by ring)
  · have h := graphAverage_energy_bound hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V ha u hrad
    rw [hE] at h
    exact h.trans_eq (by ring)

theorem graphAverage_unit_pairing_error (ha : (a : ℝ) < 1) {T lam : ℝ}
    (hC : (C : ℝ) ^ 2 ≤ 2 * T * p) (u v : graph B)
    (hu : IsFormEigenfunction B lam u) (hv : IsFormEigenfunction B lam v)
    (hunitu : ‖scalarMap B u‖ = 1) (hunitv : ‖scalarMap B v‖ = 1)
    (hradu : angularProjection hp ho hR W.measurable_ennDensity (scalarMap B u) = scalarMap B u)
    (hradv : angularProjection hp ho hR W.measurable_ennDensity (scalarMap B v) = scalarMap B v) :
    |(∫ x, scalarMap V (av u) x * scalarMap V (av v) x ∂ν) - inner ℝ (scalarMap B u) (scalarMap B v)| ≤
      (8 * T / ((p : ℝ) * (1 - (a : ℝ)))) * lam := by
  have hEu : energy B u u = lam := by simpa only [hunitu, one_pow, mul_one] using form_eigen_energy B hu
  have hEv : energy B v v = lam := by simpa only [hunitv, one_pow, mul_one] using form_eigen_energy B hv
  have hU := graphProfile_variance_energy hp W ho hR hpos hLip hbound hb hd ha hC u hradu
  have hV := graphProfile_variance_energy hp W ho hR hpos hLip hbound hb hd ha hC v hradv
  rw [← ProductAverage.remainder_norm_sq_centered, hEu] at hU
  rw [← ProductAverage.remainder_norm_sq_centered, hEv] at hV
  apply (graphAverage_pairing_error hp W ho hR hpos hLip hbound hrmin hlow hb hn hd V u v hradu hradv).trans
  have hnon := sq_nonneg (‖gp u - ProductAverage.projection ν (beta p) (gp u)‖ -
    ‖gp v - ProductAverage.projection ν (beta p) (gp v)‖)
  have he : 8 * T * lam / ((p : ℝ) * (1 - (a : ℝ))) =
      (8 * T / ((p : ℝ) * (1 - (a : ℝ)))) * lam := by ring
  rw [he] at hU hV
  nlinarith

end HotSpots.Barrel
