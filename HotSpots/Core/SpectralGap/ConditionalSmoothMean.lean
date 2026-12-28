import HotSpots.Core.SpectralGap.ConditionalGradientData
import HotSpots.Core.SpectralGap.LocalClassicalGradient

/-! Ambient C1 inputs have the conditional weak gradient in the original
Sobolev sense; no regularity of the parameter outside the domain is used. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

theorem cylinderTest_contDiff {n : ℕ} {F : Space (n + 1) → ℝ} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (Function.uncurry (fun y x => F (Cylinder.point n (x, y)))) :=
  hF.comp ((Cylinder.point n).contDiff.comp (contDiff_snd.prodMk contDiff_fst))

theorem fiberAverage_differentiableOn {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ)
    {B : Set (Space n)} (ho : IsOpen B) {a : Space n → ℝ} (ha₁ : ContDiffOn ℝ 1 a B)
    {F : Space (n + 1) → ℝ} (hF : ContDiff ℝ 1 F) :
    DifferentiableOn ℝ (fiberAverage A ε a F) B := by
  have ht := cylinderTest_contDiff hF
  intro y hy
  exact (conditional_average_hasFDerivAt hA ε ho ha₁ ht.continuous.continuousOn
    ((parameterDerivative_continuousOn isOpen_univ ht.contDiffOn).mono (subset_univ _))
    (fun z _ x _ => parameter_differentiableAt isOpen_univ ht.contDiffOn (mem_univ (z, x))) hy).differentiableAt.differentiableWithinAt

theorem fiberAverage_gradient {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ)
    {B : Set (Space n)} (ho : IsOpen B) {a : Space n → ℝ} (ha₁ : ContDiffOn ℝ 1 a B)
    {F : Space (n + 1) → ℝ} (hF : ContDiff ℝ 1 F) {y : Space n} (hy : y ∈ B) :
    gradient (fiberAverage A ε a F) y = meanGradient A ε a F (gradient F) y := by
  have ht := cylinderTest_contDiff hF
  have h := conditional_average_gradient_of_smooth hA ε ho ha₁ isOpen_univ ht.contDiffOn (subset_univ _) hy
  have he : (fun x => gradient (fun z => F (Cylinder.point n (x, z))) y) =
      (fun x => Cylinder.transverse n (gradient F (Cylinder.point n (x, y)))) := by
    funext x
    exact Cylinder.transverse_section_gradient x y (hF.differentiable (by norm_num) _)
  rw [he] at h
  exact h

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]
  (ha₁ : ContDiffOn ℝ 1 a B) {C : ℝ} (hg : ∀ y ∈ B, ‖gradient a y‖ ≤ C)

include ha₁ hg in
theorem smoothMean_hasH1Gradient {F : Space (n + 1) → ℝ} (hF : ContDiff ℝ 1 F)
    (hF₂ : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure)
    (hG₂ : MemLp (gradient F) 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    HasH1Gradient B (fiberAverage A ε a F) (meanGradient A ε a F (gradient F)) := by
  have hmean := (marginalProbability hA hε ho a hc ha hR hn).memLp_iff.mp
    (probability_fiberAverage_memLp hA hε ho a hc ha hR hn hF₂)
  have hgrad := (marginalProbability hA hε ho a hc ha hR hn).memLp_iff.mp
    (probability_meanGradient_memLp hA hε ho a hc ha hR hn ha₁ hg hF₂ hG₂)
  have he : gradient (fiberAverage A ε a F) =ᵐ[volume.restrict B] meanGradient A ε a F (gradient F) :=
    (ae_restrict_mem ho.measurableSet).mono fun y hy => fiberAverage_gradient hA ε ho ha₁ hF hy
  exact (hasH1Gradient_of_differentiableOn ho (fiberAverage_differentiableOn hA ε ho ha₁ hF)
    hmean (MemLp.ae_eq he.symm hgrad)).congr EventuallyEq.rfl he

end HotSpots.ConditionalKernel
