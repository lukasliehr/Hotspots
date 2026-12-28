import HotSpots.UpperBound.GaussianDomainIntegral
import HotSpots.UpperBound.CompactConvolutionCalculus
import HotSpots.Heat.Continuity.CompactSupportedParameterIntegral
import HotSpots.UpperBound.CompactFunctionDerivative
import HotSpots.Heat.Continuity.ClosureContinuousL2

/-! Time differentiation of the actual Gaussian domain integral and its
heat equation. The continuous inclusion then supplies the L2 derivative. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat

def logKernelTimeDerivative (d : ℕ) (q : ℝ × Space d) : ℝ :=
  (-((d : ℝ) / 2) + Real.exp (-q.1) * ‖q.2‖ ^ 2 / 4) * logKernel d q

theorem logKernelTimeDerivative_contDiff (d : ℕ) : ContDiff ℝ ∞ (logKernelTimeDerivative d) :=
  (contDiff_const.add (((contDiff_fst.neg.exp).mul
    ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const 4)).mul (logKernel_contDiff d)

theorem logKernelTimeDerivative_eq (d : ℕ) (s : ℝ) (x : Space d) :
    logKernelTimeDerivative d (s, x) = Real.exp s * (Δ (kernel d (Real.exp s))) x := by
  rw [kernel_laplacian d (Real.exp_pos s)]
  unfold logKernelTimeDerivative
  rw [logKernel_eq, Real.exp_neg]
  field_simp
  <;> ring

theorem logKernel_hasDerivAt (d : ℕ) (s : ℝ) (x : Space d) :
    HasDerivAt (fun r => logKernel d (r, x)) (logKernelTimeDerivative d (s, x)) s := by
  have hh := (kernel_heat_equation d (Real.exp_pos s) x).comp s (Real.hasDerivAt_exp s)
  simpa only [Function.comp_def, ← logKernel_eq, ← logKernelTimeDerivative_eq, mul_comm] using hh

def logDomainTimeDerivative {d : ℕ} (D : Set (Space d)) (q : ℝ × Space d) : ℝ :=
  ∫ y in D, logKernelTimeDerivative d (q.1, q.2 - y)

theorem logDomainTimeDerivative_contDiff {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) : ContDiff ℝ ∞ (logDomainTimeDerivative D) := by
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  change ContDiff ℝ ∞ (fun q : ℝ × Space d => ∫ y in D, logKernelTimeDerivative d (q.1, q.2 - y))
  apply CompactSupported.contDiff_integral (μ := volume.restrict D)
    (F := fun q : (ℝ × Space d) × Space d => logKernelTimeDerivative d (q.1.1, q.1.2 - q.2)) hb.isCompact_closure
    ((ae_restrict_mem ho.measurableSet).mono fun y hy => subset_closure hy)
  exact (logKernelTimeDerivative_contDiff d).comp
    ((contDiff_fst.fst).prodMk (contDiff_fst.snd.sub contDiff_snd))

theorem logDomainIntegral_hasDerivAt {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (s : ℝ) (x : Space d) :
    HasDerivAt (fun r => logDomainIntegral D (r, x)) (logDomainTimeDerivative D (s, x)) s := by
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  apply compactSupportedParameterIntegral_hasDerivAt (μ := volume.restrict D)
    (F := fun r y => logKernel d (r, x - y))
    (F' := fun r y => logKernelTimeDerivative d (r, x - y)) hb.isCompact_closure
    ((ae_restrict_mem ho.measurableSet).mono fun y hy => subset_closure hy)
  · exact (logKernel_contDiff d).continuous.comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  · exact (logKernelTimeDerivative_contDiff d).continuous.comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  · exact fun r y => logKernel_hasDerivAt d r (x - y)

theorem logDomainTimeDerivative_eq {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (s : ℝ) (x : Space d) :
    logDomainTimeDerivative D (s, x) = Real.exp s * (Δ (domainIntegral D (Real.exp s))) x := by
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hh := CompactSupported.convolution_laplacian (μ := volume.restrict D) hb.isCompact_closure
    ((ae_restrict_mem ho.measurableSet).mono fun y hy => subset_closure hy)
    (kernel_contDiff d (Real.exp s)) x
  change (∫ y in D, logKernelTimeDerivative d (s, x - y)) = _
  simp_rw [logKernelTimeDerivative_eq]
  rw [integral_const_mul, ← hh]
  rfl

theorem domainIntegral_heat_equation {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {t : ℝ} (ht : 0 < t) (x : Space d) :
    HasDerivAt (fun s => domainIntegral D s x) ((Δ (domainIntegral D t)) x) t := by
  have hh := (logDomainIntegral_hasDerivAt ho hb (Real.log t) x).comp t (Real.hasDerivAt_log ht.ne')
  rw [logDomainTimeDerivative_eq ho hb, Real.exp_log ht] at hh
  have hc : t * (Δ (domainIntegral D t)) x * t⁻¹ = (Δ (domainIntegral D t)) x := by
    field_simp
  rw [hc] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [Function.comp_apply, logDomainIntegral_eq, Real.exp_log hs]

end HotSpots.EuclideanHeat
