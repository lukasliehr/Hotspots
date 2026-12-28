import HotSpots.Core.Interval.IntervalPotentialCurvature
import HotSpots.Core.Interval.SpectralVariance
import HotSpots.Core.Interval.ContinuousIntervalProbability

/-! The actual probability variance inequality on (0,A), for every weak
pair and without endpoint conditions on the function being estimated. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.IntervalCurvature

open WeightedSobolev ProbabilityVariance

theorem domain_ne_zero {A : ℝ} (hA : 0 < A) : volume.restrict (Interval.domain A) ≠ 0 :=
  open_domain_measure_ne_zero (Interval.domain_open A) (Interval.domain_nonempty hA)

theorem potential_normalized_variance {A ρ : ℝ} (hA : 0 < A) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc 0 A)) (hρ : 0 < ρ)
    (hl : ∀ x ∈ Icc 0 A, ρ ≤ derivWithin (derivWithin U (Icc 0 A)) (Icc 0 A) x) :
    HasVarianceBound ((potentialWeight hA U hU).normalize (domain_ne_zero hA)) ρ⁻¹ :=
  normalized_variance_of_first_lower_bound (potentialWeight hA U hU) (Interval.domain_open A)
    (Interval.domain_convex A).isPreconnected (Interval.neumannSpectrum hA _)
    (Interval.neumann_zero hA _) (domain_ne_zero hA) hρ
    (potential_first_value_lower_bound hA U hU hl)

theorem potential_normalized_integral {A : ℝ} (hA : 0 < A) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc 0 A)) (F : Space 1 → ℝ) :
    (∫ x, F x ∂((potentialWeight hA U hU).normalize (domain_ne_zero hA)).measure) =
      (∫ t in Ioo 0 A, Real.exp (-U t))⁻¹ *
        ∫ t in Ioo 0 A, Real.exp (-U t) * F (RealLine.point t) := by
  have hm : (potentialWeight hA U hU).measure.real univ = ∫ t in Ioo 0 A, Real.exp (-U t) := by
    have hi := potentialWeight_integral hA U hU (fun _ => 1)
    simpa only [integral_const, smul_eq_mul, mul_one] using hi
  rw [BoundedWeight.integral_normalize, potentialWeight_integral, hm, smul_eq_mul]

theorem potential_real_variance {A ρ : ℝ} (hA : 0 < A) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc 0 A)) (hρ : 0 < ρ)
    (hl : ∀ x ∈ Icc 0 A, ρ ≤ derivWithin (derivWithin U (Icc 0 A)) (Icc 0 A) x)
    {f g : ℝ → ℝ} (hf : RealLine.HasWeakDerivative (Ioo 0 A) f g) :
    variance (ContinuousInterval.probability hA (fun x => Real.exp (-U x))
      hU.neg.exp.continuousOn (fun x _ => Real.exp_pos (-U x))) f ≤
      ρ⁻¹ * ∫ x, g x ^ 2 ∂ContinuousInterval.probability hA (fun x => Real.exp (-U x))
        hU.neg.exp.continuousOn (fun x _ => Real.exp_pos (-U x)) := by
  have hi := potential_normalized_variance hA U hU hρ hl _ _ (RealLine.weakDerivative_iff_gradient.mp hf)
  unfold variance at hi ⊢
  simp only [potential_normalized_integral, ContinuousInterval.probability_integral,
    Function.comp_apply, RealLine.coordinate_point, smul_eq_mul] at hi ⊢
  simpa only [RealLine.norm_point, Real.norm_eq_abs, sq_abs] using hi

end HotSpots.IntervalCurvature
