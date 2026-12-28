import HotSpots.Core.Interval.IntervalNeumannGap
import HotSpots.Core.Interval.SpectralVariance
import HotSpots.Core.SpectralGap.ConditionalCovariance

/-! The uniform perturbed interval gap bounds conditional variance for every original weak pair. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.IntervalPerturbation

def uniformGap (A ε : ℝ) : ℝ := Real.exp (-ε * A ^ 2) * (1 + Real.pi ^ 2 / A ^ 2)

theorem uniformGap_pos (A ε : ℝ) : 0 < uniformGap A ε := by
  unfold uniformGap
  positivity

theorem probability_variance_bound {A a ε : ℝ} (hA : 0 < A) (ha : 2 ≤ a) (hε : 0 ≤ ε) :
    ProbabilityVariance.HasVarianceBound (probabilityWeight hA a ε) (uniformGap A ε)⁻¹ :=
  WeightedSobolev.normalized_variance_of_first_lower_bound (boundedDensity hA a ε)
    (Interval.domain_open A) (Interval.domain_convex A).isPreconnected
    (Interval.neumannSpectrum hA _) (Interval.neumann_zero hA _) (domain_measure_ne_zero hA)
    (uniformGap_pos A ε) (neumann_gap_lower_bound hA ha hε)

theorem conditional_variance_bound {A a ε : ℝ} (hA : 0 < A) (ha : 2 ≤ a) (hε : 0 ≤ ε)
    {f g : ℝ → ℝ} (hf : RealLine.HasWeakDerivative (Ioo 0 A) f g) :
    ConditionalKernel.fiberVariance A ε a f ≤
      (uniformGap A ε)⁻¹ * ConditionalKernel.average A ε a (fun x => g x ^ 2) := by
  have hi := probability_variance_bound hA ha hε _ _ (RealLine.weakDerivative_iff_gradient.mp hf)
  rw [ConditionalKernel.fiberVariance_eq hA ε a hf.1]
  unfold ProbabilityVariance.variance at hi
  simpa only [probabilityWeight_integral_ambient, ConditionalKernel.probabilityDensity_eq_rho,
    Function.comp_apply, RealLine.coordinate_point, RealLine.norm_point, Real.norm_eq_abs, sq_abs,
    ConditionalKernel.average, smul_eq_mul] using hi

end HotSpots.IntervalPerturbation
