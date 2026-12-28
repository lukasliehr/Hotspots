import HotSpots.Core.SpectralGap.ConditionalVarianceContinuity
import HotSpots.Core.SpectralGap.CylinderTransverseDerivative
import HotSpots.Barrel.RadialSpectrum.L2VectorMultiplier

/-! The candidate conditional weak gradient is an actual L2 vector field.
Its covariance correction is a constructed bounded linear operator. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

theorem parameterGradient_aestronglyMeasurable {n : ℕ} {B : Set (Space n)} {a : Space n → ℝ}
    (ho : IsOpen B) (ha₁ : ContDiffOn ℝ 1 a B) :
    AEStronglyMeasurable (gradient a) (volume.restrict B) := by
  apply ContinuousOn.aestronglyMeasurable _ ho.measurableSet
  exact (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp_continuousOn
    (ha₁.continuousOn_fderiv_of_isOpen ho le_rfl)

def meanGradient {n : ℕ} (A ε : ℝ) (a : Space n → ℝ)
    (F : Space (n + 1) → ℝ) (G : Space (n + 1) → Space (n + 1)) (y : Space n) : Space n :=
  fiberAverage A ε a (fun z => Cylinder.transverse n (G z)) y -
    fiberCovariance A ε a F y • gradient a y

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]
  (ha₁ : ContDiffOn ℝ 1 a B) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y ∈ B, ‖gradient a y‖ ≤ C)

omit [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))] in
include ha₁ in
theorem probability_parameterGradient_measurable :
    AEStronglyMeasurable (gradient a) (marginalProbability hA hε ho a hc ha hR hn).measure :=
  (parameterGradient_aestronglyMeasurable ho ha₁).mono_ac
    (marginalProbability hA hε ho a hc ha hR hn).absolutelyContinuous

omit [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))] in
include hg in
theorem probability_parameterGradient_bound :
    ∀ᵐ y ∂(marginalProbability hA hε ho a hc ha hR hn).measure, ‖gradient a y‖ ≤ C :=
  (marginalProbability hA hε ho a hc ha hR hn).ae_iff.mpr
    ((ae_restrict_mem ho.measurableSet).mono fun y hy => hg y hy)

def gradientCorrectionMap : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure →L[ℝ]
    Lp (Space n) 2 (marginalProbability hA hε ho a hc ha hR hn).measure :=
  (L2VectorMultiplier.map (gradient a)
    (probability_parameterGradient_measurable hA hε ho a hc ha hR hn ha₁) hC
    (probability_parameterGradient_bound hA hε ho a hc ha hR hn hg)).comp
      (probabilityCovarianceMap hA hε ho a hc ha hR hn)

theorem gradientCorrectionMap_ae (F : Lp ℝ 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    gradientCorrectionMap hA hε ho a hc ha hR hn ha₁ hC hg F =ᵐ[
      (marginalProbability hA hε ho a hc ha hR hn).measure]
        (fun y => fiberCovariance A ε a F y • gradient a y) := by
  exact (L2VectorMultiplier.map_ae (gradient a)
    (probability_parameterGradient_measurable hA hε ho a hc ha hR hn ha₁) hC
    (probability_parameterGradient_bound hA hε ho a hc ha hR hn hg) _).trans
      ((probabilityCovarianceMap_ae hA hε ho a hc ha hR hn F).mono
        fun y hy => congrArg (fun t => t • gradient a y) hy)

include ha₁ hg in
theorem probability_meanGradient_memLp {F : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure)
    (hG : MemLp G 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    MemLp (meanGradient A ε a F G) 2 (marginalProbability hA hε ho a hc ha hR hn).measure := by
  have ht := probability_fiberAverage_memLp hA hε ho a hc ha hR hn
    ((Cylinder.transverse n).comp_memLp' hG)
  have hx := L2VectorMultiplier.memLp (gradient a)
    (probability_parameterGradient_measurable hA hε ho a hc ha hR hn ha₁)
    (probability_parameterGradient_bound hA hε ho a hc ha hR hn hg)
    (probability_fiberCovariance_memLp hA hε ho a hc ha hR hn hF)
  exact ht.sub hx

end HotSpots.ConditionalKernel
