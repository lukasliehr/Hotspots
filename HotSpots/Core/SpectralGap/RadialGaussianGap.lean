import HotSpots.Core.SpectralGap.RadialGaussianRestriction
import HotSpots.Core.SpectralGap.IntervalEndpointLimit

/-! The radial variance bound on (0,R), obtained from the actual truncated
probabilities. Only local absolute continuity away from zero and full
weighted L2 data are required. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.RadialGaussian

open RealLine

theorem truncated_integral_tendsto (n : ℕ) {R : ℝ} (hR : 0 < R)
    {F : ℝ → ℝ} (hF : Integrable F (probability n hR)) :
    Tendsto (fun j => ∫ x, F x ∂truncatedProbability n (endpointSequence_pos hR j) (endpointSequence_lt hR j))
      atTop (𝓝 (∫ x, F x ∂probability n hR)) := by
  have hZ : Tendsto (fun j => ∫ x in Ioo (endpointSequence R j) R, density n x)
      atTop (𝓝 (mass n R)) :=
    integral_Ioo_endpoint_tendsto (fun j => (endpointSequence_pos hR j).le)
      (endpointSequence_tendsto R) (density_integrable n R)
  have hM := integral_Ioo_endpoint_tendsto (fun j => (endpointSequence_pos hR j).le)
    (endpointSequence_tendsto R) (probability_integrable_density n hR hF)
  simp only [truncatedProbability_integral, probability_integral, smul_eq_mul]
  exact (hZ.inv₀ (mass_pos n hR).ne').mul hM

theorem truncated_variance_tendsto (n : ℕ) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ} (hf : MemLp f 2 (probability n hR)) :
    Tendsto (fun j => ProbabilityVariance.variance
      (truncatedProbability n (endpointSequence_pos hR j) (endpointSequence_lt hR j)) f)
      atTop (𝓝 (ProbabilityVariance.variance (probability n hR) f)) := by
  unfold ProbabilityVariance.variance
  exact (truncated_integral_tendsto n hR hf.integrable_sq).sub
    ((truncated_integral_tendsto n hR (hf.integrable (by norm_num))).pow 2)

theorem radial_variance_gap (n : ℕ) {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hac : ∀ ε ∈ Ioo 0 R, AbsolutelyContinuousOnInterval f ε R)
    (hf : MemLp f 2 (probability n hR)) (hg : MemLp (deriv f) 2 (probability n hR)) :
    ProbabilityVariance.variance (probability n hR) f ≤
      (1 / 2 : ℝ) * ∫ x, (deriv f x) ^ 2 ∂probability n hR := by
  apply le_of_tendsto_of_tendsto (truncated_variance_tendsto n hR hf)
    ((truncated_integral_tendsto n hR hg.integrable_sq).const_mul (1 / 2))
  filter_upwards [] with j
  exact truncated_probability_variance n (endpointSequence_pos hR j) (endpointSequence_lt hR j)
    (ac_weakPair_on_positive_interval n hR (endpointSequence_pos hR j) (endpointSequence_lt hR j)
      (hac _ ⟨endpointSequence_pos hR j, endpointSequence_lt hR j⟩) hf hg)

theorem local_ac_continuousOn {R : ℝ} {f : ℝ → ℝ}
    (hac : ∀ ε ∈ Ioo 0 R, AbsolutelyContinuousOnInterval f ε R) : ContinuousOn f (Ioo 0 R) := by
  intro x hx
  have hεR : x / 2 < R := (half_lt_self hx.1).trans hx.2
  have hc : ContinuousOn f (Icc (x / 2) R) := by
    simpa only [uIcc_of_le hεR.le] using (hac (x / 2) ⟨half_pos hx.1, hεR⟩).continuousOn
  exact ((hc x ⟨(half_lt_self hx.1).le, hx.2.le⟩).continuousAt
    (Icc_mem_nhds (half_lt_self hx.1) hx.2)).continuousWithinAt

theorem radial_variance_gap_of_integrable_energy (n : ℕ) {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hac : ∀ ε ∈ Ioo 0 R, AbsolutelyContinuousOnInterval f ε R)
    (henergy : Integrable (fun x => f x ^ 2 + (deriv f x) ^ 2) (probability n hR)) :
    ProbabilityVariance.variance (probability n hR) f ≤
      (1 / 2 : ℝ) * ∫ x, (deriv f x) ^ 2 ∂probability n hR := by
  have hμ : probability n hR ≪ volume.restrict (Ioo 0 R) := withDensity_absolutelyContinuous _ _
  have hfm : AEStronglyMeasurable f (probability n hR) :=
    ((local_ac_continuousOn hac).aestronglyMeasurable measurableSet_Ioo).mono_ac hμ
  have hgm := aestronglyMeasurable_deriv f (probability n hR)
  have hfi : Integrable (fun x => f x ^ 2) (probability n hR) := by
    apply henergy.mono' (hfm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.pow_apply]
    nlinarith only [sq_nonneg (deriv f x)]
  have hgi : Integrable (fun x => (deriv f x) ^ 2) (probability n hR) := by
    apply henergy.mono' (hgm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.pow_apply]
    nlinarith only [sq_nonneg (f x)]
  exact radial_variance_gap n hR hac ((memLp_two_iff_integrable_sq hfm).mpr hfi)
    ((memLp_two_iff_integrable_sq hgm).mpr hgi)

end HotSpots.RadialGaussian
