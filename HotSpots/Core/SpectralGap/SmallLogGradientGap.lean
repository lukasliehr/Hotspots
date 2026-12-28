import HotSpots.Core.SpectralGap.DensityChangeEnergy
import HotSpots.Core.SpectralGap.ProbabilityVariance

/-! A positive C1 density with small logarithmic gradient transfers an
actual variance bound, with the stated explicit denominator. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.DensityChange

open WeightedSobolev ProbabilityVariance

variable {d : ℕ} {K : Set (Space d)} (W : Weight K) [IsFiniteMeasure (volume.restrict K)]
  [IsProbabilityMeasure W.measure]
  (ho : IsOpen K) (hK : Bornology.IsBounded K) (hc : Convex ℝ K) (hnK : K.Nonempty)
  (h : Space d → ℝ) (hh : ContDiffOn ℝ 1 h K) {m M : ℝ} (hm : 0 < m)
  (hl : ∀ x ∈ K, m ≤ h x) (hu : ∀ x ∈ K, h x ≤ M)
  (hn : (∫ x, h x ∂W.measure) = 1) {δ : ℝ} (hδ : 0 ≤ δ)
  (hg : ∀ x ∈ K, ‖gradient (fun y => Real.log (h y)) x‖ ≤ δ)
  {C s : ℝ} (hC : 0 < C) (hP : HasVarianceBound W C) (hs : 0 < s)
  (hd : 0 < 1 - C * δ ^ 2 / 4 * (2 + s⁻¹))

include hK hc hnK hδ hg hC hP hs hd in
theorem centered_variance_change_bound {F : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient K F G)
    (hz : (∫ x, F x ∂(weight W ho h hh.continuousOn hm hl hu hn).measure) = 0) :
    (∫ x, F x ^ 2 ∂(weight W ho h hh.continuousOn hm hl hu hn).measure) ≤
      (C * (1 + s) / (1 - C * δ ^ 2 / 4 * (2 + s⁻¹))) *
        ∫ x, ‖G x‖ ^ 2 ∂(weight W ho h hh.continuousOn hm hl hu hn).measure := by
  have hp : ∀ x ∈ K, 0 < h x := fun x hx => hm.trans_le (hl x hx)
  have heta := sqrt_hasWeightedH1Gradient W ho hK hc hnK hh hp hu hδ hg
  have hprod := sqrt_mul_hasWeightedH1Gradient W ho hK hc hnK hh hp hu hδ hg hf
  have hnorm := integral_sqrt_sq W ho h hm hl hn
  have he := hP _ _ ((hasWeightedH1Gradient_iff W).mp heta)
  have heUpper := he.trans (mul_le_mul_of_nonneg_left
    (sqrt_gradient_energy_le W ho hK hc hnK h hh hm hl hu hn hδ hg) hC.le)
  change (∫ x, Real.sqrt (h x) ^ 2 ∂W.measure) - (∫ x, Real.sqrt (h x) ∂W.measure) ^ 2 ≤
    C * (δ ^ 2 / 4) at heUpper
  rw [hnorm] at heUpper
  have horth : (∫ x, (Real.sqrt (h x) * F x) * Real.sqrt (h x) ∂W.measure) = 0 :=
    (integral_sqrt_mul_inner W ho h hh.continuousOn hm hl hu hn F).trans hz
  have hlow := FiniteMean.probability_orthogonal_variance_lower heta.1 hprod.1 hnorm horth
  rw [integral_sqrt_mul_sq W ho h hh.continuousOn hm hl hu hn F] at hlow
  have hhigh := (hP _ _ ((hasWeightedH1Gradient_iff W).mp hprod)).trans
    (mul_le_mul_of_nonneg_left (sqrt_product_energy_le W ho hK hc hnK h hh hm hl hu hn hδ hg hf hs) hC.le)
  unfold ProbabilityVariance.variance at hhigh
  rw [integral_sqrt_mul_sq W ho h hh.continuousOn hm hl hu hn F] at hhigh
  have ht : 0 ≤ ∫ x, F x ^ 2 ∂(weight W ho h hh.continuousOn hm hl hu hn).measure :=
    integral_nonneg fun _ => sq_nonneg _
  have ha : 1 - C * δ ^ 2 / 4 ≤ (∫ x, Real.sqrt (h x) ∂W.measure) ^ 2 := by linarith
  have hbase := (mul_le_mul_of_nonneg_right ha ht).trans (hlow.trans hhigh)
  calc
    _ ≤ (C * (1 + s) * (∫ x, ‖G x‖ ^ 2 ∂(weight W ho h hh.continuousOn hm hl hu hn).measure)) /
        (1 - C * δ ^ 2 / 4 * (2 + s⁻¹)) := by
      apply (le_div_iff₀ hd).mpr
      nlinarith [hbase]
    _ = _ := by ring

include hK hc hnK hδ hg hC hP hs hd in
theorem small_log_gradient_gap :
    HasVarianceBound (weight W ho h hh.continuousOn hm hl hu hn)
      (C * (1 + s) / (1 - C * δ ^ 2 / 4 * (2 + s⁻¹))) := by
  intro F G hf
  let V := weight W ho h hh.continuousOn hm hl hu hn
  let c := ∫ x, F x ∂V.measure
  have hfV := V.memLp_iff.mpr hf.1
  have hfc : HasH1Gradient K (fun x => F x - c) G := by
    have ht := hf.sub (hasH1Gradient_const K c)
    have he : (G - fun _ => 0) = G := by
      funext x
      exact sub_zero _
    rw [he] at ht
    exact ht
  have hz : (∫ x, F x - c ∂V.measure) = 0 := ProbabilityVariance.integral_center hfV
  have hbound := centered_variance_change_bound W ho hK hc hnK h hh hm hl hu hn hδ hg hC hP hs hd hfc hz
  rw [variance_eq_centered hfV]
  exact hbound

end HotSpots.DensityChange
