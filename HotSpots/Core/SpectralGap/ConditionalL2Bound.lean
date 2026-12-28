import HotSpots.Core.SpectralGap.ConditionalMeasure
import HotSpots.Core.SpectralGap.WeightedCylinderSections

/-! Conditional Jensen on almost every actual cylinder fiber gives the
L2 contraction from the joint probability space to its marginal. -/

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
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem fiberAverage_jensen_ae {F : Space (n + 1) → E}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    ∀ᵐ y ∂(marginalProbability hA hε ho a hc ha hR hn).measure,
      ‖fiberAverage A ε a F y‖ ^ 2 ≤ fiberAverage A ε a (fun z => ‖F z‖ ^ 2) y := by
  apply (marginalProbability hA hε ho a hc ha hR hn).ae_iff.mpr
  filter_upwards [Cylinder.weighted_memLp_sections (jointProbability hA hε ho a hc ha hR hn) hF] with y hy
  exact average_jensen hA ε (a y) hy

theorem probability_fiberAverage_memLp {F : Space (n + 1) → E}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    MemLp (fiberAverage A ε a F) 2 (marginalProbability hA hε ho a hc ha hR hn).measure := by
  have hm := (probability_fiberAverage_integrable hA hε ho a hc ha hR hn
    (hF.integrable (by norm_num))).aestronglyMeasurable
  have hi := probability_fiberAverage_integrable hA hε ho a hc ha hR hn hF.norm.integrable_sq
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply Integrable.mono' hi (hm.norm.pow 2)
  filter_upwards [fiberAverage_jensen_ae hA hε ho a hc ha hR hn hF] with y hy
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using hy

theorem probability_fiberAverage_norm_sq_bound {F : Space (n + 1) → E}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    (∫ y, ‖fiberAverage A ε a F y‖ ^ 2 ∂(marginalProbability hA hε ho a hc ha hR hn).measure) ≤
      ∫ z, ‖F z‖ ^ 2 ∂(jointProbability hA hε ho a hc ha hR hn).measure := by
  rw [probability_integral_eq_marginal_average hA hε ho a hc ha hR hn hF.norm.integrable_sq]
  exact integral_mono_ae (probability_fiberAverage_memLp hA hε ho a hc ha hR hn hF).norm.integrable_sq
    (probability_fiberAverage_integrable hA hε ho a hc ha hR hn hF.norm.integrable_sq)
    (fiberAverage_jensen_ae hA hε ho a hc ha hR hn hF)

end HotSpots.ConditionalKernel
