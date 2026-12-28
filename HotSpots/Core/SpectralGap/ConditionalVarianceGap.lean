import HotSpots.Core.SpectralGap.IntervalConditionalGap
import HotSpots.Core.SpectralGap.ConditionalSobolevMap
import HotSpots.Sobolev.Cylinder.CylinderSlices

/-! Total variance and the integrated axial gap for the actual joint probability.
The weak slicing theorem used here is already proved by smooth approximation and closedness. -/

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

theorem total_variance {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    ProbabilityVariance.variance (jointProbability hA hε ho a hc ha hR hn).measure F =
      (∫ y, conditionalVariance A ε a F y ∂(marginalProbability hA hε ho a hc ha hR hn).measure) +
        ProbabilityVariance.variance (marginalProbability hA hε ho a hc ha hR hn).measure
          (fiberAverage A ε a F) := by
  rw [probability_integral_conditionalVariance hA hε ho a hc ha hR hn hF]
  unfold ProbabilityVariance.variance
  rw [probability_integral_eq_marginal_average hA hε ho a hc ha hR hn (hF.integrable (by norm_num))]
  ring

theorem conditional_variance_gap (hbounded : Bornology.IsBounded B) (hconv : Convex ℝ B)
    {F : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (Cylinder.domain A B) F G) :
    (∫ y, conditionalVariance A ε a F y ∂(marginalProbability hA hε ho a hc ha hR hn).measure) ≤
      (IntervalPerturbation.uniformGap A ε)⁻¹ *
        ∫ z, (Cylinder.axial n (G z)) ^ 2 ∂(jointProbability hA hε ho a hc ha hR hn).measure := by
  let J := jointProbability hA hε ho a hc ha hR hn
  let M := marginalProbability hA hε ho a hc ha hR hn
  have hF := J.memLp_iff.mpr hf.1
  have hG : MemLp (fun z => Cylinder.axial n (G z)) 2 J.measure :=
    (Cylinder.axial n).comp_memLp' (J.memLp_iff.mpr hf.2.1)
  have hsections : ∀ᵐ y ∂M.measure, RealLine.HasWeakDerivative (Ioo 0 A)
      (fun x => F (Cylinder.point n (x, y))) (fun x => Cylinder.axial n (G (Cylinder.point n (x, y)))) :=
    M.ae_iff.mpr (Cylinder.weak_pair_sections hA ho hbounded hconv hn hf)
  rw [probability_integral_eq_marginal_average hA hε ho a hc ha hR hn hG.integrable_sq,
    ← integral_const_mul]
  apply integral_mono_ae (probability_conditionalVariance_integrable hA hε ho a hc ha hR hn hF)
    ((probability_fiberAverage_integrable hA hε ho a hc ha hR hn hG.integrable_sq).const_mul _)
  filter_upwards [hsections, M.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with y hy hyB
  exact IntervalPerturbation.conditional_variance_bound hA (ha y hyB).1 hε hy

end HotSpots.ConditionalKernel
