import HotSpots.Foundations.GaussianInitialLimit
import HotSpots.Foundations.ProbabilityKernel
import HotSpots.Foundations.L2ConcentratedAveraging

/-! The Gaussian kernels are probability kernels concentrating at zero;
their convolutions converge in the actual ambient L2 norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology Convolution
namespace HotSpots.EuclideanHeat

def probabilityKernel (d : ℕ) (t : ℝ) : Mollification.ProbabilityKernel d :=
  if ht : 0 < t then
    ⟨kernel d t, fun x => (kernel_pos d ht x).le, kernel_integrable d ht, kernel_mass d ht⟩
  else
    ⟨kernel d 1, fun x => (kernel_pos d zero_lt_one x).le,
      kernel_integrable d zero_lt_one, kernel_mass d zero_lt_one⟩

theorem probabilityKernel_apply (d : ℕ) {t : ℝ} (ht : 0 < t) (x : Space d) :
    probabilityKernel d t x = kernel d t x := by simp [probabilityKernel, ht]

theorem probabilityKernel_measure_real (d : ℕ) {t : ℝ} (ht : 0 < t)
    {S : Set (Space d)} (hS : MeasurableSet S) :
    (probabilityKernel d t).measure.real S = ∫ x in S, kernel d t x := by
  calc
    _ = ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂(probabilityKernel d t).measure := by
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x, probabilityKernel d t x * S.indicator (fun _ => (1 : ℝ)) x :=
      (probabilityKernel d t).integral_measure _
    _ = ∫ x, S.indicator (kernel d t) x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ S <;> simp [hx, probabilityKernel_apply d ht]
    _ = _ := integral_indicator hS

theorem probabilityKernel_tail (d : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    (probabilityKernel d t).measure.real (closedBall (0 : Space d) r)ᶜ ≤
      Real.exp ((d : ℝ) / 2 * Real.log 2) * Real.exp (-r ^ 2 / (8 * t)) := by
  have hm : MeasurableSet (closedBall (0 : Space d) r)ᶜ := isClosed_closedBall.measurableSet.compl
  rw [probabilityKernel_measure_real d ht hm]
  have h := translated_tail_bound (d := d) (t := t) (r := r)
    (A := (closedBall (0 : Space d) r)ᶜ) ht hr (0 : Space d) hm
    (fun y hy => by
      have hh : r < ‖y‖ := by simpa using hy
      simpa using hh.le)
  simpa only [zero_sub, kernel, norm_neg] using h

theorem probabilityKernel_concentrates (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => (probabilityKernel d t).measure.real (closedBall (0 : Space d) r)ᶜ)
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ (gaussian_tail_tendsto d hr)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact probabilityKernel_tail d ht hr.le

theorem gaussian_average_error_tendsto {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Space d → E} (hf : MemLp f 2 volume) :
    Tendsto (fun t => ∫ x, ‖L2Translation.average (probabilityKernel d t).measure f x - f x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  L2Translation.average_error_tendsto_raw_of_mass (fun t => (probabilityKernel d t).measure)
    (fun _ hr => probabilityKernel_concentrates d hr) hf

theorem gaussian_convolution_error_tendsto {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Space d → E} (hf : MemLp f 2 volume) :
    Tendsto (fun t => ∫ x, ‖(kernel d t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  apply (gaussian_average_error_tendsto hf).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : ⇑(probabilityKernel d t) = kernel d t := funext (probabilityKernel_apply d ht)
  simp only [Mollification.ProbabilityKernel.average_eq_convolution, he]

end HotSpots.EuclideanHeat
