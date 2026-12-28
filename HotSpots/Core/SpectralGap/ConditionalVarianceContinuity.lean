import HotSpots.Core.SpectralGap.ConditionalCovarianceMap

/-! Integrated conditional variance is a continuous quadratic expression
in the actual joint L2 class and its constructed conditional mean. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]

theorem probability_integral_conditionalVariance_lp
    (F : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    (∫ y, conditionalVariance A ε a F y ∂(marginalProbability hA hε ho a hc ha hR hn).measure) =
      ‖F‖ ^ 2 - ‖probabilityAverageMap hA hε ho a hc ha hR hn F‖ ^ 2 := by
  rw [probability_integral_conditionalVariance hA hε ho a hc ha hR hn (Lp.memLp F),
    BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae ((probabilityAverageMap_ae hA hε ho a hc ha hR hn F).mono
    fun _ hy => congrArg (fun t => t ^ 2) hy)]

theorem probability_integral_conditionalVariance_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure}
    {G : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure} (h : Tendsto F l (𝓝 G)) :
    Tendsto (fun i => ∫ y, conditionalVariance A ε a (F i) y
      ∂(marginalProbability hA hε ho a hc ha hR hn).measure) l
      (𝓝 (∫ y, conditionalVariance A ε a G y ∂(marginalProbability hA hε ho a hc ha hR hn).measure)) := by
  simp_rw [probability_integral_conditionalVariance_lp hA hε ho a hc ha hR hn]
  exact (h.norm.pow 2).sub
    ((((probabilityAverageMap hA hε ho a hc ha hR hn).continuous.tendsto G).comp h).norm.pow 2)

end HotSpots.ConditionalKernel
