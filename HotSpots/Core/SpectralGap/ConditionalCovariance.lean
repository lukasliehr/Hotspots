import HotSpots.Core.SpectralGap.ConditionalAverageMap
import HotSpots.Core.SpectralGap.L2Covariance

/-! The conditional covariance estimate retains the conditional variance
of an arbitrary L2 input, with the exact coordinate-variance factor. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

def fiberVariance (A ε a : ℝ) (f : ℝ → ℝ) : ℝ :=
  average A ε a (fun x => (f x - average A ε a f) ^ 2)

theorem fiberVariance_nonneg {A : ℝ} (hA : 0 < A) (ε a : ℝ) (f : ℝ → ℝ) :
    0 ≤ fiberVariance A ε a f := by
  unfold fiberVariance average
  exact integral_nonneg fun x => mul_nonneg (rho_pos hA ε a x).le (sq_nonneg _)

theorem fiberVariance_eq {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) :
    fiberVariance A ε a f = average A ε a (fun x => f x ^ 2) - average A ε a f ^ 2 := by
  have h := FiniteMean.probability_variance_eq ((conditionalMeasure_memLp_iff hA ε a f 2).mpr hf)
  simpa only [conditionalMeasure_integral hA, fiberVariance] using h

theorem coordinate_memLp (A : ℝ) : MemLp (fun x : ℝ => x) 2 (volume.restrict (Ioo 0 A)) := by
  apply MemLp.of_bound continuous_id.aestronglyMeasurable A
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2.le

theorem covariance_eq_centered_l2 {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) :
    covariance A ε a f = average A ε a (fun x => (x - mean A ε a) * (f x - average A ε a f)) := by
  have h := FiniteMean.probability_covariance_centered
    ((conditionalMeasure_memLp_iff hA ε a (fun x => x) 2).mpr (coordinate_memLp A))
    ((conditionalMeasure_memLp_iff hA ε a f 2).mpr hf)
  simpa only [conditionalMeasure_integral hA, average_id, covariance] using h

theorem covariance_sq_le_variance_product {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) :
    covariance A ε a f ^ 2 ≤ variance A ε a * fiberVariance A ε a f := by
  have hx := (conditionalMeasure_memLp_iff hA ε a (fun x => x) 2).mpr (coordinate_memLp A)
  have hfc := (conditionalMeasure_memLp_iff hA ε a f 2).mpr hf
  have h := FiniteMean.integral_mul_sq_le (hx.sub (memLp_const (mean A ε a)))
    (hfc.sub (memLp_const (average A ε a f)))
  change (∫ x, (x - mean A ε a) * (f x - average A ε a f) ∂conditionalMeasure hA ε a) ^ 2 ≤
    (∫ x, (x - mean A ε a) ^ 2 ∂conditionalMeasure hA ε a) *
      (∫ x, (f x - average A ε a f) ^ 2 ∂conditionalMeasure hA ε a) at h
  simpa only [conditionalMeasure_integral hA, ← covariance_eq_centered_l2 hA ε a hf,
    ← variance_eq_average_centered hA, fiberVariance] using h

theorem covariance_sq_le {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) :
    covariance A ε a f ^ 2 ≤ A ^ 2 * fiberVariance A ε a f :=
  (covariance_sq_le_variance_product hA ε a hf).trans
    (mul_le_mul_of_nonneg_right (variance_le hA ε a) (fiberVariance_nonneg hA ε a f))

theorem covariance_sq_le_secondMoment {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) :
    covariance A ε a f ^ 2 ≤ A ^ 2 * average A ε a (fun x => f x ^ 2) := by
  apply (covariance_sq_le hA ε a hf).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
  rw [fiberVariance_eq hA ε a hf]
  exact sub_le_self _ (sq_nonneg _)

end HotSpots.ConditionalKernel
