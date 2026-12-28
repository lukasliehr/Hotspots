import HotSpots.Core.SpectralGap.ConditionalGradientData
import HotSpots.Core.SpectralGap.WeightedYoung

/-! The sharp conditional-gradient energy estimate, retaining the actual
conditional variance, holds for the constructed L2 candidate pair. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]
  (ha₁ : ContDiffOn ℝ 1 a B) {C : ℝ} (hg : ∀ y ∈ B, ‖gradient a y‖ ≤ C)

include hg in
theorem probability_correction_norm_sq_bound_ae {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    ∀ᵐ y ∂(marginalProbability hA hε ho a hc ha hR hn).measure,
      ‖fiberCovariance A ε a F y • gradient a y‖ ^ 2 ≤ A ^ 2 * C ^ 2 * conditionalVariance A ε a F y := by
  filter_upwards [probability_parameterGradient_bound hA hε ho a hc ha hR hn hg,
    probability_fiberCovariance_sq_bound_ae hA hε ho a hc ha hR hn hF] with y hy hx
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ fiberCovariance A ε a F y ^ 2 * C ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _)
    _ ≤ (A ^ 2 * conditionalVariance A ε a F y) * C ^ 2 :=
      mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ = _ := by ring

include ha₁ hg in
theorem meanGradient_energy_bound {F : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure)
    (hG : MemLp G 2 (jointProbability hA hε ho a hc ha hR hn).measure) {s : ℝ} (hs : 0 < s) :
    (∫ y, ‖meanGradient A ε a F G y‖ ^ 2 ∂(marginalProbability hA hε ho a hc ha hR hn).measure) ≤
      (1 + s) * (∫ z, ‖Cylinder.transverse n (G z)‖ ^ 2 ∂(jointProbability hA hε ho a hc ha hR hn).measure) +
        (1 + s⁻¹) * A ^ 2 * C ^ 2 *
          ∫ y, conditionalVariance A ε a F y ∂(marginalProbability hA hε ho a hc ha hR hn).measure := by
  have ht : MemLp (fun z => Cylinder.transverse n (G z)) 2
      (jointProbability hA hε ho a hc ha hR hn).measure := (Cylinder.transverse n).comp_memLp' hG
  have hm := probability_fiberAverage_memLp hA hε ho a hc ha hR hn ht
  have hv := probability_conditionalVariance_integrable hA hε ho a hc ha hR hn hF
  have hi : (∫ y, ‖meanGradient A ε a F G y‖ ^ 2 ∂(marginalProbability hA hε ho a hc ha hR hn).measure) ≤
      (∫ y, (1 + s) * ‖fiberAverage A ε a (fun z => Cylinder.transverse n (G z)) y‖ ^ 2 +
        ((1 + s⁻¹) * A ^ 2 * C ^ 2) * conditionalVariance A ε a F y
        ∂(marginalProbability hA hε ho a hc ha hR hn).measure) := by
    apply integral_mono_ae (probability_meanGradient_memLp hA hε ho a hc ha hR hn ha₁ hg hF hG).norm.integrable_sq
      ((hm.norm.integrable_sq.const_mul _).add (hv.const_mul _))
    filter_upwards [probability_correction_norm_sq_bound_ae hA hε ho a hc ha hR hn hg hF] with y hy
    apply (norm_sub_sq_le_weighted _ _ hs).trans
    change (1 + s) * ‖fiberAverage A ε a (fun z => Cylinder.transverse n (G z)) y‖ ^ 2 +
      (1 + s⁻¹) * ‖fiberCovariance A ε a F y • gradient a y‖ ^ 2 ≤
      (1 + s) * ‖fiberAverage A ε a (fun z => Cylinder.transverse n (G z)) y‖ ^ 2 +
        ((1 + s⁻¹) * A ^ 2 * C ^ 2) * conditionalVariance A ε a F y
    refine add_le_add le_rfl ?_
    calc
      _ ≤ (1 + s⁻¹) * (A ^ 2 * C ^ 2 * conditionalVariance A ε a F y) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by ring
  rw [integral_add
    (f := fun y => (1 + s) * ‖fiberAverage A ε a (fun z => Cylinder.transverse n (G z)) y‖ ^ 2)
    (g := fun y => ((1 + s⁻¹) * A ^ 2 * C ^ 2) * conditionalVariance A ε a F y)
    (hm.norm.integrable_sq.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul] at hi
  refine hi.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left (probability_fiberAverage_norm_sq_bound hA hε ho a hc ha hR hn ht)
    (show 0 ≤ 1 + s by positivity)

include ha₁ in
theorem meanGradient_dimension_energy_bound {F : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure)
    (hG : MemLp G 2 (jointProbability hA hε ho a hc ha hR hn).measure)
    (K₁ : ℝ) (hg₁ : ∀ y ∈ B, ‖gradient a y‖ ≤ K₁ / Real.sqrt n) {s : ℝ} (hs : 0 < s) :
    (∫ y, ‖meanGradient A ε a F G y‖ ^ 2 ∂(marginalProbability hA hε ho a hc ha hR hn).measure) ≤
      (1 + s) * (∫ z, ‖Cylinder.transverse n (G z)‖ ^ 2 ∂(jointProbability hA hε ho a hc ha hR hn).measure) +
        (1 + s⁻¹) * (A ^ 2 * K₁ ^ 2 / n) *
          ∫ y, conditionalVariance A ε a F y ∂(marginalProbability hA hε ho a hc ha hR hn).measure := by
  have h := meanGradient_energy_bound hA hε ho a hc ha hR hn ha₁ hg₁ hF hG hs
  have he : (1 + s⁻¹) * A ^ 2 * (K₁ / Real.sqrt n) ^ 2 = (1 + s⁻¹) * (A ^ 2 * K₁ ^ 2 / n) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rwa [he] at h

end HotSpots.ConditionalKernel
