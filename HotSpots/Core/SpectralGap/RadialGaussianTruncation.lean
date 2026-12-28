import HotSpots.Core.SpectralGap.RadialGaussianPotential
import HotSpots.Core.Interval.IntervalCurvatureGap

/-! The exact radial variance bound on each positive truncated interval.
The singular endpoint will be recovered by convergence of the moments. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.RadialGaussian

def truncatedProbability (n : ℕ) {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) : Measure ℝ :=
  ContinuousInterval.probability hεR (density n) (density_continuous n).continuousOn
    (fun x hx => density_pos n (r := x) (hε.trans_le hx.1))

instance truncatedProbability_isProbability (n : ℕ) {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    IsProbabilityMeasure (truncatedProbability n hε hεR) := by
  unfold truncatedProbability
  infer_instance

theorem truncatedProbability_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) (F : ℝ → E) :
    (∫ x, F x ∂truncatedProbability n hε hεR) =
      (∫ x in Ioo ε R, density n x)⁻¹ • ∫ x in Ioo ε R, density n x • F x :=
  ContinuousInterval.probability_integral hεR (density n) (density_continuous n).continuousOn _ F

theorem truncated_probability_variance (n : ℕ) {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {f g : ℝ → ℝ} (hf : RealLine.HasWeakDerivative (Ioo ε R) f g) :
    ProbabilityVariance.variance (truncatedProbability n hε hεR) f ≤
      (1 / 2 : ℝ) * ∫ x, g x ^ 2 ∂truncatedProbability n hε hεR := by
  have hi := IntervalCurvature.interval_curvature_gap hεR (potential n) (potential_contDiffOn n hε)
    (ρ := 2) (by norm_num) (potential_curvature n hε hεR) hf
  have he : truncatedProbability n hε hεR =
      ContinuousInterval.probability hεR (fun x => Real.exp (-potential n x))
        (potential_contDiffOn n hε).neg.exp.continuousOn (fun x _ => Real.exp_pos (-potential n x)) := by
    apply ContinuousInterval.probability_congr hεR
    intro x hx
    exact density_eq_exp_potential n (hε.trans_le hx.1)
  rw [← he] at hi
  simpa only [one_div] using hi

end HotSpots.RadialGaussian
