import HotSpots.Core.SpectralGap.ConditionalCovariance
import HotSpots.Sobolev.Calculus.BoundedL2Composition

/-! The actual conditional covariance belongs to the marginal L2 space.
The integrated conditional variance has the exact second-moment identity. -/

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

omit [IsFiniteMeasure (volume.restrict B)] in
theorem probability_head_mul_memLp {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    MemLp (fun z => (Cylinder.coordinate n z).1 * F z) 2
      (jointProbability hA hε ho a hc ha hR hn).measure := by
  apply L2Composition.bounded_smul_memLp (C := A) (Cylinder.coordinate n).continuous.fst.aestronglyMeasurable hF
  apply (jointProbability hA hε ho a hc ha hR hn).ae_iff.mpr
  filter_upwards [ae_restrict_mem (Cylinder.domain_open ho).measurableSet] with z hz
  change (Cylinder.coordinate n z).1 ∈ Ioo 0 A ∧ (Cylinder.coordinate n z).2 ∈ B at hz
  rw [Real.norm_eq_abs, abs_of_pos hz.1.1]
  exact hz.1.2.le

omit [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))] in
theorem probability_mean_mul_memLp {g : Space n → ℝ}
    (hg : MemLp g 2 (marginalProbability hA hε ho a hc ha hR hn).measure) :
    MemLp (fun y => mean A ε (a y) * g y) 2
      (marginalProbability hA hε ho a hc ha hR hn).measure := by
  have hm : AEStronglyMeasurable (fun y => mean A ε (a y)) (volume.restrict B) :=
    ((mean_continuous hA ε).comp_continuousOn hc).aestronglyMeasurable ho.measurableSet
  apply L2Composition.bounded_smul_memLp (C := A)
    (hm.mono_ac (marginalProbability hA hε ho a hc ha hR hn).absolutelyContinuous) hg
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mean_nonneg hA ε (a y))]
    exact mean_le hA ε (a y)

theorem fiberAverage_head_mul (F : Space (n + 1) → ℝ) (y : Space n) :
    fiberAverage A ε a (fun z => (Cylinder.coordinate n z).1 * F z) y =
      average A ε (a y) (fun x => x * F (Cylinder.point n (x, y))) := by
  unfold fiberAverage
  simp only [Cylinder.coordinate_point]

def fiberCovariance (A ε : ℝ) (a : Space n → ℝ) (F : Space (n + 1) → ℝ) (y : Space n) : ℝ :=
  covariance A ε (a y) (fun x => F (Cylinder.point n (x, y)))

def conditionalVariance (A ε : ℝ) (a : Space n → ℝ) (F : Space (n + 1) → ℝ) (y : Space n) : ℝ :=
  fiberVariance A ε (a y) (fun x => F (Cylinder.point n (x, y)))

theorem probability_fiberCovariance_memLp {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    MemLp (fiberCovariance A ε a F) 2 (marginalProbability hA hε ho a hc ha hR hn).measure := by
  have hx := probability_fiberAverage_memLp hA hε ho a hc ha hR hn
    (probability_head_mul_memLp hA hε ho a hc ha hR hn hF)
  have hm := probability_mean_mul_memLp hA hε ho a hc ha hR hn
    (probability_fiberAverage_memLp hA hε ho a hc ha hR hn hF)
  have he : (fun y => fiberAverage A ε a (fun z => (Cylinder.coordinate n z).1 * F z) y -
      mean A ε (a y) * fiberAverage A ε a F y) = fiberCovariance A ε a F := by
    funext y
    rw [fiberAverage_head_mul]
    rfl
  exact he ▸ hx.sub hm

theorem probability_conditionalVariance_eq_ae {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    conditionalVariance A ε a F =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure]
      (fun y => fiberAverage A ε a (fun z => F z ^ 2) y - fiberAverage A ε a F y ^ 2) := by
  apply (marginalProbability hA hε ho a hc ha hR hn).ae_iff.mpr
  filter_upwards [Cylinder.weighted_memLp_sections (jointProbability hA hε ho a hc ha hR hn) hF] with y hy
  exact fiberVariance_eq hA ε (a y) hy

theorem probability_conditionalVariance_integrable {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    Integrable (conditionalVariance A ε a F) (marginalProbability hA hε ho a hc ha hR hn).measure := by
  exact ((probability_fiberAverage_integrable hA hε ho a hc ha hR hn hF.integrable_sq).sub
    (probability_fiberAverage_memLp hA hε ho a hc ha hR hn hF).integrable_sq).congr
      (probability_conditionalVariance_eq_ae hA hε ho a hc ha hR hn hF).symm

theorem probability_integral_conditionalVariance {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    (∫ y, conditionalVariance A ε a F y ∂(marginalProbability hA hε ho a hc ha hR hn).measure) =
      (∫ z, F z ^ 2 ∂(jointProbability hA hε ho a hc ha hR hn).measure) -
        ∫ y, fiberAverage A ε a F y ^ 2 ∂(marginalProbability hA hε ho a hc ha hR hn).measure := by
  rw [integral_congr_ae (probability_conditionalVariance_eq_ae hA hε ho a hc ha hR hn hF),
    integral_sub (f := fiberAverage A ε a (fun z => F z ^ 2)) (g := fun y => fiberAverage A ε a F y ^ 2)
      (probability_fiberAverage_integrable hA hε ho a hc ha hR hn hF.integrable_sq)
      (probability_fiberAverage_memLp hA hε ho a hc ha hR hn hF).integrable_sq,
    ← probability_integral_eq_marginal_average hA hε ho a hc ha hR hn hF.integrable_sq]

theorem probability_fiberCovariance_sq_bound_ae {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    ∀ᵐ y ∂(marginalProbability hA hε ho a hc ha hR hn).measure,
      fiberCovariance A ε a F y ^ 2 ≤ A ^ 2 * conditionalVariance A ε a F y := by
  apply (marginalProbability hA hε ho a hc ha hR hn).ae_iff.mpr
  filter_upwards [Cylinder.weighted_memLp_sections (jointProbability hA hε ho a hc ha hR hn) hF] with y hy
  exact covariance_sq_le hA ε (a y) hy

theorem probability_integral_fiberCovariance_sq_le {F : Space (n + 1) → ℝ}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    (∫ y, fiberCovariance A ε a F y ^ 2 ∂(marginalProbability hA hε ho a hc ha hR hn).measure) ≤
      A ^ 2 * ∫ y, conditionalVariance A ε a F y ∂(marginalProbability hA hε ho a hc ha hR hn).measure := by
  rw [← integral_const_mul]
  exact integral_mono_ae (probability_fiberCovariance_memLp hA hε ho a hc ha hR hn hF).integrable_sq
    ((probability_conditionalVariance_integrable hA hε ho a hc ha hR hn hF).const_mul _)
    (probability_fiberCovariance_sq_bound_ae hA hε ho a hc ha hR hn hF)

end HotSpots.ConditionalKernel
