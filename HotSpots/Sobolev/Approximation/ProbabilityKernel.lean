import HotSpots.Sobolev.Approximation.L2Averaging
import HotSpots.Sobolev.WeakGradient.LocalMollification

/-! Actual nonnegative unit-mass kernels and their L² approximation property. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal Convolution

namespace HotSpots.Mollification

structure ProbabilityKernel (d : ℕ) where
  toFun : Space d → ℝ
  nonneg : ∀ x, 0 ≤ toFun x
  integrable : Integrable toFun volume
  integral_one : (∫ x, toFun x) = 1

instance {d : ℕ} : CoeFun (ProbabilityKernel d) (fun _ => Space d → ℝ) :=
  ⟨ProbabilityKernel.toFun⟩

namespace ProbabilityKernel

variable {d : ℕ}

def measure (k : ProbabilityKernel d) : Measure (Space d) :=
  volume.withDensity (fun x => ENNReal.ofReal (k x))

instance probabilityMeasure (k : ProbabilityKernel d) : IsProbabilityMeasure k.measure where
  measure_univ := by
    rw [measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal k.integrable (Eventually.of_forall k.nonneg),
      k.integral_one, ENNReal.ofReal_one]

theorem integral_measure (k : ProbabilityKernel d) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space d → E) :
    (∫ x, f x ∂k.measure) = ∫ x, k x • f x := by
  have hm : AEMeasurable (fun x => Real.toNNReal (k x)) volume :=
    k.integrable.aestronglyMeasurable.aemeasurable.real_toNNReal
  change (∫ x, f x ∂volume.withDensity (fun x => (Real.toNNReal (k x) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul₀ hm]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (Real.toNNReal (k x) : ℝ) • f x = _
    rw [Real.coe_toNNReal _ (k.nonneg x)]

theorem ae_norm_le (k : ProbabilityKernel d) {r : ℝ}
    (hs : tsupport k ⊆ closedBall (0 : Space d) r) :
    ∀ᵐ x ∂k.measure, ‖x‖ ≤ r := by
  apply (ae_withDensity_iff' k.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mpr
  exact Eventually.of_forall fun x hx => by
    have hn : k x ≠ 0 := fun h => hx (by rw [h, ENNReal.ofReal_zero])
    have hmem : x ∈ tsupport k := subset_closure hn
    simpa only [mem_closedBall, dist_zero_right] using hs hmem

theorem average_eq_convolution (k : ProbabilityKernel d) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space d → E) (x : Space d) :
    L2Translation.average k.measure f x =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  rw [L2Translation.average, k.integral_measure, convolution_def]
  rfl

def ofBump (φ : ContDiffBump (0 : Space d)) : ProbabilityKernel d where
  toFun := φ.normed volume
  nonneg := φ.nonneg_normed
  integrable := φ.integrable_normed
  integral_one := φ.integral_normed

theorem ofBump_tsupport (φ : ContDiffBump (0 : Space d)) :
    tsupport (ofBump φ) = closedBall (0 : Space d) φ.rOut := φ.tsupport_normed_eq

theorem measures_concentrate {ι : Type*} {l : Filter ι} (k : ι → ProbabilityKernel d)
    (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hs : ∀ i, tsupport (k i) ⊆ closedBall (0 : Space d) (r i)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ᵐ h ∂(k i).measure, ‖h‖ ≤ δ := by
  intro δ hδ
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with i hi
  exact ((k i).ae_norm_le (hs i)).mono fun h hh => hh.trans hi.le

theorem convolution_error_memLp (k : ProbabilityKernel d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Space d → E} (hf : MemLp f 2 volume) :
    MemLp (fun x => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x) 2 volume := by
  simpa only [average_eq_convolution] using L2Translation.average_error_memLp_raw k.measure hf

theorem convolution_error_tendsto {ι : Type*} {l : Filter ι}
    (k : ι → ProbabilityKernel d) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hs : ∀ i, tsupport (k i) ⊆ closedBall (0 : Space d) (r i))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Space d → E} (hf : MemLp f 2 volume) :
    Tendsto (fun i => ∫ x, ‖(k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ ^ 2)
      l (𝓝 0) := by
  simpa only [average_eq_convolution] using
    L2Translation.average_error_tendsto_raw (fun i => (k i).measure)
      (measures_concentrate k r hr hs) hf

theorem convolution_local_error_tendsto {ι : Type*} {l : Filter ι}
    (k : ι → ProbabilityKernel d) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hs : ∀ i, tsupport (k i) ⊆ closedBall (0 : Space d) (r i))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Space d → E} (hf : MemLp f 2 volume) (K : Set (Space d)) :
    Tendsto (fun i => ∫ x in K, ‖(k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x‖ ^ 2)
      l (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun i => setIntegral_le_integral ((k i).convolution_error_memLp hf).norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _))
  exact convolution_error_tendsto k r hr hs hf

end ProbabilityKernel
end HotSpots.Mollification
