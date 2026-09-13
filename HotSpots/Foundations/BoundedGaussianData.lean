import HotSpots.Foundations.GaussianMeasureL2
import HotSpots.Foundations.GaussianProbability

/-! Bounded measurable domain data defines a finite compactly supported
measure; its Gaussian heat has the required smoothness and L2 initial limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric Laplacian
open scoped Topology ContDiff Convolution
namespace HotSpots.EuclideanHeat
variable {d : ℕ} {D : Set (Space d)}

def dataMeasure (D : Set (Space d)) (q : Space d → ℝ) : Measure (Space d) :=
  (volume.restrict D).withDensity (fun x => ENNReal.ofReal (q x))

theorem dataMeasure_le {q : Space d → ℝ} (hq : ∀ᵐ x ∂volume.restrict D, q x ≤ 1) :
    dataMeasure D q ≤ volume.restrict D := by
  have hh : (volume.restrict D).withDensity (fun x => ENNReal.ofReal (q x)) ≤
      (volume.restrict D).withDensity (fun _ => (1 : ENNReal)) :=
    withDensity_mono (hq.mono fun x hx => by simpa using ENNReal.ofReal_le_ofReal hx)
  have he : (volume.restrict D).withDensity (fun _ => (1 : ENNReal)) = volume.restrict D := by
    rw [withDensity_const, one_smul]
  rw [he] at hh
  exact hh

theorem dataMeasure_finite (hb : Bornology.IsBounded D) {q : Space d → ℝ}
    (hq : ∀ᵐ x ∂volume.restrict D, q x ≤ 1) : IsFiniteMeasure (dataMeasure D q) := by
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  exact isFiniteMeasure_of_le (volume.restrict D) (dataMeasure_le hq)

theorem dataMeasure_support (ho : IsOpen D) (q : Space d → ℝ) :
    ∀ᵐ y ∂dataMeasure D q, y ∈ closure D :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem ho.measurableSet).mono fun y hy => subset_closure hy)

theorem dataMeasure_integral {q : Space d → ℝ}
    (hq : AEStronglyMeasurable q (volume.restrict D))
    (h0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ q x) (f : Space d → ℝ) :
    (∫ x, f x ∂dataMeasure D q) = ∫ x in D, q x * f x := by
  have hm : AEMeasurable (fun x => Real.toNNReal (q x)) (volume.restrict D) :=
    hq.aemeasurable.real_toNNReal
  change (∫ x, f x ∂(volume.restrict D).withDensity (fun x => (Real.toNNReal (q x) : ENNReal))) = _
  rw [integral_withDensity_eq_integral_smul₀ hm]
  apply integral_congr_ae
  filter_upwards [h0] with x hx
  change (Real.toNNReal (q x) : ℝ) * f x = _
  rw [Real.coe_toNNReal _ hx]

theorem dataMeasure_gaussian_eq {q : Space d → ℝ}
    (hq : AEStronglyMeasurable q (volume.restrict D))
    (h0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ q x) (t : ℝ) (x : Space d) :
    measureIntegral (dataMeasure D q) t x = ∫ y in D, kernel d t (x - y) * q y := by
  rw [measureIntegral, dataMeasure_integral hq h0]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => mul_comm _ _

theorem dataMeasure_gaussian_nonneg (q : Space d → ℝ) {t : ℝ} (ht : 0 < t) (x : Space d) :
    0 ≤ measureIntegral (dataMeasure D q) t x := integral_nonneg fun _ => (kernel_pos d ht _).le

theorem dataMeasure_gaussian_le_one {q : Space d → ℝ}
    (hq : ∀ᵐ x ∂volume.restrict D, q x ≤ 1) {t : ℝ} (ht : 0 < t) (x : Space d) :
    measureIntegral (dataMeasure D q) t x ≤ 1 := by
  apply le_trans _ (domainIntegral_le_one D ht x)
  exact integral_mono_measure (dataMeasure_le hq)
    (Eventually.of_forall fun _ => (kernel_pos d ht _).le)
    (translated_kernel_integrable d ht x).integrableOn

theorem dataMeasure_gaussian_convolution (ho : IsOpen D) {q : Space d → ℝ}
    (hq : AEStronglyMeasurable q (volume.restrict D))
    (h0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ q x) (t : ℝ) (x : Space d) :
    measureIntegral (dataMeasure D q) t x =
      (kernel d t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D.indicator q) x := by
  rw [dataMeasure_gaussian_eq hq h0, convolution_lsmul_swap]
  rw [← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ D <;> simp [hy, smul_eq_mul]

theorem bounded_data_memLp (hb : Bornology.IsBounded D) {q : Space d → ℝ}
    (hq : AEStronglyMeasurable q (volume.restrict D))
    (h0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ q x)
    (h1 : ∀ᵐ x ∂volume.restrict D, q x ≤ 1) : MemLp q 2 (volume.restrict D) := by
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  apply MemLp.of_bound hq 1
  filter_upwards [h0, h1] with x hx0 hx1
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1

theorem dataMeasure_gaussian_initial (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {q : Space d → ℝ} (hq : AEStronglyMeasurable q (volume.restrict D))
    (h0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ q x)
    (h1 : ∀ᵐ x ∂volume.restrict D, q x ≤ 1) :
    Tendsto (fun t => ∫ x in D, ‖measureIntegral (dataMeasure D q) t x - q x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hqL := bounded_data_memLp hb hq h0 h1
  have hext : MemLp (D.indicator q) 2 volume := (memLp_indicator_iff_restrict ho.measurableSet).mpr hqL
  have hi := gaussian_average_error_tendsto hext
  have hloc : Tendsto (fun t => ∫ x in D,
      ‖L2Translation.average (probabilityKernel d t).measure (D.indicator q) x - D.indicator q x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun t => setIntegral_le_integral
        (L2Translation.average_error_memLp_raw (probabilityKernel d t).measure hext).norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)) hi
  apply hloc.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [Mollification.ProbabilityKernel.average_eq_convolution,
    show ⇑(probabilityKernel d t) = kernel d t from funext (probabilityKernel_apply d ht),
    ← dataMeasure_gaussian_convolution ho hq h0, indicator_of_mem hx]

end HotSpots.EuclideanHeat
