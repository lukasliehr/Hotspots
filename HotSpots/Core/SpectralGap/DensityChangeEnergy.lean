import HotSpots.Core.SpectralGap.ChangedDensity
import HotSpots.Core.SpectralGap.DensitySquareRoot
import HotSpots.Core.SpectralGap.WeightedYoung

/-! Exact energy estimates for the square-root density and its product
with an arbitrary actual weak pair. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.DensityChange

open WeightedSobolev

theorem sqrt_gradient_sq_ae {d : ℕ} {K : Set (Space d)} (W : Weight K) (ho : IsOpen K)
    (h : Space d → ℝ) (hh : ContDiffOn ℝ 1 h K) (hp : ∀ x ∈ K, 0 < h x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ x ∈ K, ‖gradient (fun y => Real.log (h y)) x‖ ≤ δ) :
    ∀ᵐ x ∂W.measure, ‖gradient (fun y => Real.sqrt (h y)) x‖ ^ 2 ≤ δ ^ 2 / 4 * Real.sqrt (h x) ^ 2 := by
  apply W.ae_iff.mpr
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  calc
    _ ≤ (δ / 2 * Real.sqrt (h x)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (sqrt_gradient_bound ho hh hp hδ hg hx) 2
    _ = _ := by ring

variable {d : ℕ} {K : Set (Space d)} (W : Weight K) [IsFiniteMeasure (volume.restrict K)]
  (ho : IsOpen K) (hK : Bornology.IsBounded K) (hc : Convex ℝ K) (hnK : K.Nonempty)
  (h : Space d → ℝ) (hh : ContDiffOn ℝ 1 h K) {m M : ℝ} (hm : 0 < m)
  (hl : ∀ x ∈ K, m ≤ h x) (hu : ∀ x ∈ K, h x ≤ M)
  (hn : (∫ x, h x ∂W.measure) = 1) {δ : ℝ} (hδ : 0 ≤ δ)
  (hg : ∀ x ∈ K, ‖gradient (fun y => Real.log (h y)) x‖ ≤ δ)

include ho hK hc hnK hh hm hl hu hn hδ hg in
theorem sqrt_gradient_energy_le : (∫ x, ‖gradient (fun y => Real.sqrt (h y)) x‖ ^ 2 ∂W.measure) ≤ δ ^ 2 / 4 := by
  have hp : ∀ x ∈ K, 0 < h x := fun x hx => hm.trans_le (hl x hx)
  have hw := sqrt_hasWeightedH1Gradient W ho hK hc hnK hh hp hu hδ hg
  have hi := integral_mono_ae hw.2.1.norm.integrable_sq (hw.1.integrable_sq.const_mul (δ ^ 2 / 4))
    (sqrt_gradient_sq_ae W ho h hh hp hδ hg)
  rw [integral_const_mul, integral_sqrt_sq W ho h hm hl hn, mul_one] at hi
  exact hi

include hK hc hnK hδ hg in
theorem sqrt_product_energy_le {F : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient K F G) {s : ℝ} (hs : 0 < s) :
    (∫ x, ‖Real.sqrt (h x) • G x + F x • gradient (fun y => Real.sqrt (h y)) x‖ ^ 2 ∂W.measure) ≤
      (1 + s) * (∫ x, ‖G x‖ ^ 2 ∂(weight W ho h hh.continuousOn hm hl hu hn).measure) +
        (1 + s⁻¹) * (δ ^ 2 / 4) * ∫ x, F x ^ 2 ∂(weight W ho h hh.continuousOn hm hl hu hn).measure := by
  have hp : ∀ x ∈ K, 0 < h x := fun x hx => hm.trans_le (hl x hx)
  have heta := sqrt_hasWeightedH1Gradient W ho hK hc hnK hh hp hu hδ hg
  have hprod := sqrt_mul_hasWeightedH1Gradient W ho hK hc hnK hh hp hu hδ hg hf
  have hb : ∀ᵐ x ∂W.measure, ‖Real.sqrt (h x)‖ ≤ Real.sqrt M := by
    apply W.ae_iff.mpr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hu x hx)
  have hleft : MemLp (fun x => Real.sqrt (h x) • G x) 2 W.measure :=
    L2Composition.bounded_smul_memLp heta.1.1 (W.memLp_iff.mpr hf.2.1) hb
  have hi : (∫ x, ‖Real.sqrt (h x) • G x + F x • gradient (fun y => Real.sqrt (h y)) x‖ ^ 2 ∂W.measure) ≤
      ∫ x, (1 + s) * ‖Real.sqrt (h x) • G x‖ ^ 2 +
        ((1 + s⁻¹) * (δ ^ 2 / 4)) * (Real.sqrt (h x) * F x) ^ 2 ∂W.measure := by
    apply integral_mono_ae hprod.2.1.norm.integrable_sq
      ((hleft.norm.integrable_sq.const_mul _).add (hprod.1.integrable_sq.const_mul _))
    filter_upwards [sqrt_gradient_sq_ae W ho h hh hp hδ hg] with x hx
    have hq : ‖F x • gradient (fun y => Real.sqrt (h y)) x‖ ^ 2 ≤ δ ^ 2 / 4 * (Real.sqrt (h x) * F x) ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      calc
        _ ≤ F x ^ 2 * (δ ^ 2 / 4 * Real.sqrt (h x) ^ 2) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
        _ = _ := by ring
    have hy := norm_sub_sq_le_weighted (Real.sqrt (h x) • G x)
      (-(F x • gradient (fun y => Real.sqrt (h y)) x)) hs
    simp only [sub_neg_eq_add, norm_neg] at hy
    apply hy.trans
    change (1 + s) * ‖Real.sqrt (h x) • G x‖ ^ 2 +
      (1 + s⁻¹) * ‖F x • gradient (fun y => Real.sqrt (h y)) x‖ ^ 2 ≤
      (1 + s) * ‖Real.sqrt (h x) • G x‖ ^ 2 + ((1 + s⁻¹) * (δ ^ 2 / 4)) * (Real.sqrt (h x) * F x) ^ 2
    refine add_le_add le_rfl ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hq (show 0 ≤ 1 + s⁻¹ by positivity)
  rw [integral_add (f := fun x => (1 + s) * ‖Real.sqrt (h x) • G x‖ ^ 2)
    (g := fun x => ((1 + s⁻¹) * (δ ^ 2 / 4)) * (Real.sqrt (h x) * F x) ^ 2)
    (hleft.norm.integrable_sq.const_mul _) (hprod.1.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_sqrt_smul_norm_sq W ho h hh.continuousOn hm hl hu hn G,
    integral_sqrt_mul_sq W ho h hh.continuousOn hm hl hu hn F] at hi
  exact hi

end HotSpots.DensityChange
