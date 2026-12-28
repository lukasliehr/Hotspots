import HotSpots.Core.SpectralGap.GaussianBallGap
import HotSpots.Core.SpectralGap.PartitionRegularity
import HotSpots.Core.SpectralGap.SmallLogGradientGap

/-! The normalized finite partition function relative to the actual Gaussian ball probability. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.GaussianBall

instance ball_volume_finite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
  ⟨by simpa using (isBounded_ball (x := (0 : Space n)) (r := R)).measure_lt_top (μ := volume)⟩

def partitionAverage (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (A ε : ℝ) (a : Space n → ℝ) : ℝ :=
  ∫ y, ConditionalKernel.partition A ε (a y) ∂probability n hn hR

def partitionRatio (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (A ε : ℝ) (a : Space n → ℝ) (y : Space n) : ℝ :=
  (partitionAverage n hn hR A ε a)⁻¹ * ConditionalKernel.partition A ε (a y)

variable {n : ℕ} (hn : 0 < n) {R A ε b : ℝ} (hR : 0 < R) (hA : 0 < A) (hε : 0 ≤ ε)
    {a : Space n → ℝ} (ha : ContinuousOn a (ball (0 : Space n) R))
    (hb : ∀ y ∈ ball (0 : Space n) R, a y ∈ Icc 2 b)

include hA hε ha hb in
theorem partition_memLp (p : ℝ≥0∞) :
    MemLp (fun y => ConditionalKernel.partition A ε (a y)) p (probability n hn hR) := by
  have hm := (((ConditionalKernel.partition_continuous A ε).comp_continuousOn ha).aestronglyMeasurable
    measurableSet_ball).mono_ac (probability_absolutelyContinuous n hn hR)
  apply MemLp.of_bound hm A
  filter_upwards [ae_mem_ball n hn hR] with y hy
  change ‖ConditionalKernel.partition A ε (a y)‖ ≤ A
  rw [Real.norm_eq_abs, abs_of_pos (ConditionalKernel.partition_pos hA ε (a y))]
  exact (ConditionalKernel.partition_bounds_on hA hε hb y hy).2.2

include hA hε ha hb in
theorem partitionAverage_bounds :
    A * Real.exp (-b * A - ε * A ^ 2) ≤ partitionAverage n hn hR A ε a ∧
      partitionAverage n hn hR A ε a ≤ A := by
  have hi := (partition_memLp hn hR hA hε ha hb 1).integrable (by norm_num : (1 : ENNReal) ≤ 1)
  constructor
  · have hh := integral_mono_ae (integrable_const (A * Real.exp (-b * A - ε * A ^ 2))) hi
      ((ae_mem_ball n hn hR).mono fun y hy => (ConditionalKernel.partition_bounds_on hA hε hb y hy).2.1)
    simpa only [partitionAverage, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hh
  · have hh := integral_mono_ae hi (integrable_const A)
      ((ae_mem_ball n hn hR).mono fun y hy => (ConditionalKernel.partition_bounds_on hA hε hb y hy).2.2)
    simpa only [partitionAverage, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hh

include hA hε ha hb in
theorem partitionAverage_pos : 0 < partitionAverage n hn hR A ε a :=
  (mul_pos hA (Real.exp_pos _)).trans_le (partitionAverage_bounds hn hR hA hε ha hb).1

include ha in
theorem partitionRatio_continuousOn : ContinuousOn (partitionRatio n hn hR A ε a) (ball (0 : Space n) R) :=
  continuousOn_const.mul ((ConditionalKernel.partition_continuous A ε).comp_continuousOn ha)

include hA hε ha hb in
theorem partitionRatio_integral : (∫ y, partitionRatio n hn hR A ε a y ∂probability n hn hR) = 1 := by
  unfold partitionRatio
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (partitionAverage_pos hn hR hA hε ha hb).ne'

include hA hε ha hb in
theorem partitionRatio_lower {y : Space n} (hy : y ∈ ball (0 : Space n) R) :
    (partitionAverage n hn hR A ε a)⁻¹ * (A * Real.exp (-b * A - ε * A ^ 2)) ≤
      partitionRatio n hn hR A ε a y :=
  mul_le_mul_of_nonneg_left (ConditionalKernel.partition_bounds_on hA hε hb y hy).2.1
    (inv_pos.mpr (partitionAverage_pos hn hR hA hε ha hb)).le

include hA hε ha hb in
theorem partitionRatio_upper {y : Space n} (hy : y ∈ ball (0 : Space n) R) :
    partitionRatio n hn hR A ε a y ≤ (partitionAverage n hn hR A ε a)⁻¹ * A :=
  mul_le_mul_of_nonneg_left (ConditionalKernel.partition_bounds_on hA hε hb y hy).2.2
    (inv_pos.mpr (partitionAverage_pos hn hR hA hε ha hb)).le

def partitionWeight : WeightedSobolev.Weight (ball (0 : Space n) R) :=
  DensityChange.weight (weight n hn hR) isOpen_ball (partitionRatio n hn hR A ε a)
    (partitionRatio_continuousOn hn hR ha)
    (mul_pos (inv_pos.mpr (partitionAverage_pos hn hR hA hε ha hb)) (mul_pos hA (Real.exp_pos _)))
    (fun _ hy => partitionRatio_lower hn hR hA hε ha hb hy)
    (fun _ hy => partitionRatio_upper hn hR hA hε ha hb hy)
    (partitionRatio_integral hn hR hA hε ha hb)

instance partitionWeight_probability : IsProbabilityMeasure (partitionWeight hn hR hA hε ha hb).measure :=
  DensityChange.weight_isProbability _ _ _ _ _ _ _ _

theorem partitionWeight_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Space n → E) :
    (∫ y, F y ∂(partitionWeight hn hR hA hε ha hb).measure) =
      (partitionAverage n hn hR A ε a)⁻¹ •
        ∫ y, ConditionalKernel.partition A ε (a y) • F y ∂probability n hn hR := by
  have he : (∫ y, F y ∂(partitionWeight hn hR hA hε ha hb).measure) =
      ∫ y, partitionRatio n hn hR A ε a y • F y ∂probability n hn hR :=
    DensityChange.integral_weight (weight n hn hR) isOpen_ball (partitionRatio n hn hR A ε a)
      (partitionRatio_continuousOn hn hR ha)
      (mul_pos (inv_pos.mpr (partitionAverage_pos hn hR hA hε ha hb)) (mul_pos hA (Real.exp_pos _)))
      (fun _ hy => partitionRatio_lower hn hR hA hε ha hb hy)
      (fun _ hy => partitionRatio_upper hn hR hA hε ha hb hy)
      (partitionRatio_integral hn hR hA hε ha hb) F
  rw [he, ← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_smul _ _ _

theorem partitionRatio_contDiffOn (ha₁ : ContDiffOn ℝ 1 a (ball (0 : Space n) R)) :
    ContDiffOn ℝ 1 (partitionRatio n hn hR A ε a) (ball (0 : Space n) R) :=
  contDiffOn_const.mul ((ConditionalKernel.partition_contDiff A ε).comp_contDiffOn ha₁)

include hA hε ha hb in
theorem partitionRatio_log_gradient {y : Space n} (hy : y ∈ ball (0 : Space n) R)
    (ha₁ : ContDiffOn ℝ 1 a (ball (0 : Space n) R)) {G : ℝ} (hG : ‖gradient a y‖ ≤ G) :
    ‖gradient (fun z => Real.log (partitionRatio n hn hR A ε a z)) y‖ ≤ A * G := by
  unfold partitionRatio
  rw [ConditionalKernel.gradient_log_scaled_partition hA
    (inv_pos.mpr (partitionAverage_pos hn hR hA hε ha hb))]
  exact ConditionalKernel.gradient_log_partition_bound hA ε
    ((ha₁.differentiableOn one_ne_zero y hy).differentiableAt (isOpen_ball.mem_nhds hy)) hG

end HotSpots.GaussianBall
