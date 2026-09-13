import HotSpots.Foundations.GaussianDomainHeat

/-! Gaussian heat convolution with any finite measure of compact support.
This includes bounded measurable initial data through its density measure. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat
variable {d : ℕ}

def measureIntegral (μ : Measure (Space d)) (t : ℝ) (x : Space d) : ℝ :=
  ∫ y, kernel d t (x - y) ∂μ

def logMeasureIntegral (μ : Measure (Space d)) (q : ℝ × Space d) : ℝ :=
  ∫ y, logKernel d (q.1, q.2 - y) ∂μ

def logMeasureTimeDerivative (μ : Measure (Space d)) (q : ℝ × Space d) : ℝ :=
  ∫ y, logKernelTimeDerivative d (q.1, q.2 - y) ∂μ

theorem logMeasureIntegral_eq (μ : Measure (Space d)) (s : ℝ) (x : Space d) :
    logMeasureIntegral μ (s, x) = measureIntegral μ (Real.exp s) x := by
  simp only [logMeasureIntegral, logKernel_eq, measureIntegral]

variable (μ : Measure (Space d)) [IsFiniteMeasure μ] {K : Set (Space d)}
  (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)

include hK hμ

theorem logMeasureIntegral_contDiff : ContDiff ℝ ∞ (logMeasureIntegral μ) := by
  apply CompactSupported.contDiff_integral (μ := μ)
    (F := fun q : (ℝ × Space d) × Space d => logKernel d (q.1.1, q.1.2 - q.2)) hK hμ
  exact (logKernel_contDiff d).comp
    ((contDiff_fst.fst).prodMk (contDiff_fst.snd.sub contDiff_snd))

theorem measureIntegral_contDiff {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (measureIntegral μ t) := by
  have he : measureIntegral μ t = fun x => logMeasureIntegral μ (Real.log t, x) := by
    funext x
    rw [logMeasureIntegral_eq, Real.exp_log ht]
  rw [he]
  exact (logMeasureIntegral_contDiff μ hK hμ).comp (contDiff_const.prodMk contDiff_id)

theorem measureIntegral_joint_contDiffAt {q : ℝ × Space d} (ht : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Space d => measureIntegral μ p.1 p.2) q := by
  have hh : ContDiffAt ℝ ∞ (fun p : ℝ × Space d =>
      logMeasureIntegral μ (Real.log p.1, p.2)) q :=
    (logMeasureIntegral_contDiff μ hK hμ).contDiffAt.comp q
      ((contDiffAt_fst.log ht.ne').prodMk contDiffAt_snd)
  apply hh.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds ht)] with p hp
  rw [logMeasureIntegral_eq, Real.exp_log hp]

theorem logMeasureTimeDerivative_contDiff : ContDiff ℝ ∞ (logMeasureTimeDerivative μ) := by
  apply CompactSupported.contDiff_integral (μ := μ)
    (F := fun q : (ℝ × Space d) × Space d => logKernelTimeDerivative d (q.1.1, q.1.2 - q.2)) hK hμ
  exact (logKernelTimeDerivative_contDiff d).comp
    ((contDiff_fst.fst).prodMk (contDiff_fst.snd.sub contDiff_snd))

theorem logMeasureIntegral_hasDerivAt (s : ℝ) (x : Space d) :
    HasDerivAt (fun r => logMeasureIntegral μ (r, x)) (logMeasureTimeDerivative μ (s, x)) s := by
  apply compactSupportedParameterIntegral_hasDerivAt (μ := μ)
    (F := fun r y => logKernel d (r, x - y))
    (F' := fun r y => logKernelTimeDerivative d (r, x - y)) hK hμ
  · exact (logKernel_contDiff d).continuous.comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  · exact (logKernelTimeDerivative_contDiff d).continuous.comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  · exact fun r y => logKernel_hasDerivAt d r (x - y)

theorem logMeasureTimeDerivative_eq (s : ℝ) (x : Space d) :
    logMeasureTimeDerivative μ (s, x) = Real.exp s * (Δ (measureIntegral μ (Real.exp s))) x := by
  have hh := CompactSupported.convolution_laplacian (μ := μ) hK hμ
    (kernel_contDiff d (Real.exp s)) x
  change (∫ y, logKernelTimeDerivative d (s, x - y) ∂μ) = _
  simp_rw [logKernelTimeDerivative_eq]
  rw [integral_const_mul, ← hh]
  rfl

theorem measureIntegral_heat_equation {t : ℝ} (ht : 0 < t) (x : Space d) :
    HasDerivAt (fun s => measureIntegral μ s x) ((Δ (measureIntegral μ t)) x) t := by
  have hh := (logMeasureIntegral_hasDerivAt μ hK hμ (Real.log t) x).comp t (Real.hasDerivAt_log ht.ne')
  rw [logMeasureTimeDerivative_eq μ hK hμ, Real.exp_log ht] at hh
  have hc : t * (Δ (measureIntegral μ t)) x * t⁻¹ = (Δ (measureIntegral μ t)) x := by field_simp
  rw [hc] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [Function.comp_apply, logMeasureIntegral_eq, Real.exp_log hs]

end HotSpots.EuclideanHeat
