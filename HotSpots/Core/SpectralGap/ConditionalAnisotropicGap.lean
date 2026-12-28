import HotSpots.Core.SpectralGap.ConditionalVarianceGap

/-! Combine actual conditional and marginal variances, retaining both gradient components. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]

theorem anisotropic_variance_gap (hbounded : Bornology.IsBounded B) (hconv : Convex ℝ B)
    (ha₁ : ContDiffOn ℝ 1 a B) {K m s : ℝ} (hK : 0 ≤ K)
    (hg : ∀ y ∈ B, ‖gradient a y‖ ≤ K / Real.sqrt (n : ℝ))
    (hm : 0 ≤ m) (hM : ProbabilityVariance.HasVarianceBound (marginalProbability hA hε ho a hc ha hR hn) m)
    (hs : 0 < s) {F : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (Cylinder.domain A B) F G) :
    ProbabilityVariance.variance (jointProbability hA hε ho a hc ha hR hn).measure F ≤
      ((IntervalPerturbation.uniformGap A ε)⁻¹ * (1 + m * (1 + s⁻¹) * (A ^ 2 * K ^ 2 / (n : ℝ)))) *
        (∫ z, (Cylinder.axial n (G z)) ^ 2 ∂(jointProbability hA hε ho a hc ha hR hn).measure) +
      (m * (1 + s)) *
        ∫ z, ‖Cylinder.transverse n (G z)‖ ^ 2 ∂(jointProbability hA hε ho a hc ha hR hn).measure := by
  let J := jointProbability hA hε ho a hc ha hR hn
  let M := marginalProbability hA hε ho a hc ha hR hn
  have hF := J.memLp_iff.mpr hf.1
  have hG := J.memLp_iff.mpr hf.2.1
  have hmean := conditionalMean_hasH1Gradient hA hε ho a hc ha hR hn ha₁
    (div_nonneg hK (Real.sqrt_nonneg _)) hg hbounded hconv hf
  have hvar := hM _ _ hmean
  have henergy := meanGradient_dimension_energy_bound hA hε ho a hc ha hR hn ha₁ hF hG K hg hs
  have hmeanBound := hvar.trans (mul_le_mul_of_nonneg_left henergy hm)
  have hax := conditional_variance_gap hA hε ho a hc ha hR hn hbounded hconv hf
  have hcoef : 0 ≤ 1 + m * (1 + s⁻¹) * (A ^ 2 * K ^ 2 / (n : ℝ)) := by positivity
  rw [total_variance hA hε ho a hc ha hR hn hF]
  calc
    _ ≤ (∫ y, conditionalVariance A ε a F y ∂M.measure) + m *
        ((1 + s) * (∫ z, ‖Cylinder.transverse n (G z)‖ ^ 2 ∂J.measure) +
          (1 + s⁻¹) * (A ^ 2 * K ^ 2 / (n : ℝ)) *
            ∫ y, conditionalVariance A ε a F y ∂M.measure) := add_le_add le_rfl hmeanBound
    _ = (1 + m * (1 + s⁻¹) * (A ^ 2 * K ^ 2 / (n : ℝ))) *
        (∫ y, conditionalVariance A ε a F y ∂M.measure) +
        (m * (1 + s)) * (∫ z, ‖Cylinder.transverse n (G z)‖ ^ 2 ∂J.measure) := by ring
    _ ≤ (1 + m * (1 + s⁻¹) * (A ^ 2 * K ^ 2 / (n : ℝ))) *
        ((IntervalPerturbation.uniformGap A ε)⁻¹ * ∫ z, (Cylinder.axial n (G z)) ^ 2 ∂J.measure) +
        (m * (1 + s)) * (∫ z, ‖Cylinder.transverse n (G z)‖ ^ 2 ∂J.measure) :=
      add_le_add (mul_le_mul_of_nonneg_left hax hcoef) le_rfl
    _ = _ := by ring

end HotSpots.ConditionalKernel
