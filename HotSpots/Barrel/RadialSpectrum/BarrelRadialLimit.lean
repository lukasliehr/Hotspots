import HotSpots.Barrel.RadialSpectrum.BarrelRadialFiniteBound
import HotSpots.Core.SpectralGap.IntervalEndpointLimit

/-! Pass the radial finite-interval estimate to the null endpoint using
integrable moments. No trace at zero or limit of an endpoint term is assumed. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Barrel
open RealLine

theorem beta_truncated_integral_tendsto {p : ℕ} (hp : 0 < p) {F : ℝ → ℝ}
    (hF : Integrable F (beta p)) :
    Tendsto (fun j => ∫ s in Ioo (endpointSequence 1 j) 1, F s ∂beta p)
      atTop (𝓝 (∫ s, F s ∂beta p)) := by
  rw [beta_integral hp]
  have h := integral_Ioo_endpoint_tendsto
    (fun j => (endpointSequence_pos (by norm_num : (0 : ℝ) < 1) j).le)
    (endpointSequence_tendsto 1) ((beta_integrable_iff hp F).mp hF)
  exact h.congr (fun j => (beta_setIntegral hp
    (endpointSequence_pos (by norm_num : (0 : ℝ) < 1) j).le F).symm)

theorem radial_anchored_bound {p : ℕ} (hp : 0 < p) {H g : ℝ → ℝ}
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1)
    (h1 : H 1 = 0)
    (hd : ∀ a ∈ Ioo (0 : ℝ) 1, deriv H =ᵐ[volume.restrict (Ioo a 1)] g)
    (hH2 : MemLp H 2 (beta p)) (hg2 : MemLp (fun s => s * g s) 2 (beta p)) :
    (∫ s, H s ^ 2 ∂beta p) ≤ (4 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * g s ^ 2 ∂beta p := by
  have hEg : Integrable (fun s => s ^ 2 * g s ^ 2) (beta p) := by
    have h := hg2.integrable_sq
    change Integrable (fun s => (s * g s) ^ 2) (beta p) at h
    simpa only [mul_pow] using h
  apply le_of_tendsto_of_tendsto (beta_truncated_integral_tendsto hp hH2.integrable_sq)
    ((beta_truncated_integral_tendsto hp hEg).const_mul (4 / (p : ℝ) ^ 2))
  filter_upwards [] with j
  have hja := endpointSequence_pos (by norm_num : (0 : ℝ) < 1) j
  have hjb := endpointSequence_lt (by norm_num : (0 : ℝ) < 1) j
  exact radial_finite_bound hp hja.le hjb.le (hac _ ⟨hja, hjb⟩) h1 (hd _ ⟨hja, hjb⟩)
    (hH2.mono_measure Measure.restrict_le_self) (hg2.mono_measure Measure.restrict_le_self)

theorem variance_le_anchor {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    ProbabilityVariance.variance μ f ≤ ∫ x, (f x - c) ^ 2 ∂μ := by
  rw [FiniteMean.integral_sub_const_sq μ hf, ProbabilityVariance.variance]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  nlinarith [sq_nonneg ((∫ x, f x ∂μ) - c)]

theorem radial_variance_bound {p : ℕ} (hp : 0 < p) {f g : ℝ → ℝ}
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval f a 1)
    (hd : ∀ a ∈ Ioo (0 : ℝ) 1, deriv f =ᵐ[volume.restrict (Ioo a 1)] g)
    (hf : MemLp f 2 (beta p)) (hg : MemLp (fun s => s * g s) 2 (beta p)) :
    ProbabilityVariance.variance (beta p) f ≤
      (4 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * g s ^ 2 ∂beta p := by
  let : NeZero p := ⟨hp.ne'⟩
  apply (variance_le_anchor hf (f 1)).trans
  apply radial_anchored_bound hp (g := g)
  · intro a ha
    exact (hac a ha).fun_sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => f 1)).contDiffOn.absolutelyContinuousOnInterval
  · exact sub_self _
  · intro a ha
    simpa only [deriv_sub_const_fun] using hd a ha
  · exact hf.sub (memLp_const (f 1))
  · exact hg

theorem radial_derivative_variance_bound {p : ℕ} (hp : 0 < p) {f : ℝ → ℝ}
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval f a 1)
    (hf : MemLp f 2 (beta p)) (hg : MemLp (fun s => s * deriv f s) 2 (beta p)) :
    ProbabilityVariance.variance (beta p) f ≤
      (4 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * |deriv f s| ^ 2 ∂beta p := by
  simpa only [sq_abs] using radial_variance_bound hp hac (fun _ _ => Filter.EventuallyEq.rfl) hf hg

theorem radial_variance_of_integrable_energy {p : ℕ} (hp : 0 < p) {f : ℝ → ℝ}
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval f a 1)
    (hf : MemLp f 2 (beta p))
    (henergy : Integrable (fun s => s ^ 2 * |deriv f s| ^ 2) (beta p)) :
    ProbabilityVariance.variance (beta p) f ≤
      (4 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * |deriv f s| ^ 2 ∂beta p := by
  have hm : AEStronglyMeasurable (fun s => s * deriv f s) (beta p) :=
    measurable_id.aestronglyMeasurable.mul (aestronglyMeasurable_deriv f (beta p))
  apply radial_derivative_variance_bound hp hac hf
  apply (memLp_two_iff_integrable_sq hm).mpr
  simpa only [mul_pow, sq_abs] using henergy

/-- Apply the estimate to original L2 data once its actual local AC
representative and weak derivative have been identified. -/
theorem radial_variance_of_representative {p : ℕ} (hp : 0 < p) {f g F : ℝ → ℝ}
    (hf : MemLp f 2 (beta p)) (hg : MemLp (fun s => s * g s) 2 (beta p))
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval F a 1)
    (hrep : F =ᵐ[beta p] f)
    (hd : ∀ a ∈ Ioo (0 : ℝ) 1, deriv F =ᵐ[volume.restrict (Ioo a 1)] g) :
    ProbabilityVariance.variance (beta p) f ≤
      (4 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * g s ^ 2 ∂beta p := by
  rw [← ProbabilityVariance.variance_congr hrep]
  exact radial_variance_bound hp hac hd (hf.ae_eq hrep.symm) hg

end HotSpots.Barrel
