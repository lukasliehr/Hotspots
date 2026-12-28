import HotSpots.Core.Normalization.CoreNormalizationFiber
import HotSpots.Sobolev.Compactness.FiniteMean

/-! Exponentially small transverse average of the actual fiber error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

theorem fiberError_exponential {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        (∫ y, fiberError hD.le (hsmooth.of_le (by simp)) hb β hn u y ^ 2
          ∂GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn)) ≤ C * Real.exp (-c * n) := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  obtain ⟨C, c, hC, hc, hE⟩ := remainderPair_exponential hsmooth hcompact hβ hneg hb hD hconv
  let K : ℝ := (2 / 4 + 2 * 4) / (Real.exp (-2 * 4 - (1 : ℝ) * 4 ^ 2) / 4)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * C, c, mul_pos hK hC, hc, ?_⟩
  filter_upwards [hE, normalizedCore_eventual_bounds hsmooth hcompact hβ hneg hb hD hconv,
    (tendsto_const_div_atTop_nhds_zero_nat D).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hE hB hε
  intro hn u
  have hh := fiberError_energy_bound hD.le hψ hb β hn u (hB hn u).2.1
    (show D / n ∈ Icc 0 1 from ⟨div_nonneg hD.le (Nat.cast_nonneg _), hε.le⟩)
  calc
    _ ≤ K * _ := hh
    _ ≤ K * (C * Real.exp (-c * n)) := mul_le_mul_of_nonneg_left (hE hn u) hK.le
    _ = _ := by ring

theorem probability_mean_square_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have h := FiniteMean.integral_sub_const_sq μ hf (∫ x, f x ∂μ)
  have hn : 0 ≤ ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hμ : μ.real univ = 1 := by simp [Measure.real]
  rw [hμ, one_mul] at h
  nlinarith

theorem fiberError_mean_exponential {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        (∫ y, fiberError hD.le (hsmooth.of_le (by simp)) hb β hn u y
          ∂GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn)) ≤ C * Real.exp (-c * n) := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  obtain ⟨C, c, hC, hc, hE⟩ := fiberError_exponential hsmooth hcompact hβ hneg hb hD hconv
  refine ⟨Real.sqrt C, c / 2, Real.sqrt_pos.mpr hC, by positivity, ?_⟩
  filter_upwards [hE, normalizedCore_eventual_bounds hsmooth hcompact hβ hneg hb hD hconv] with n hE hB
  intro hn u
  have hh := (probability_mean_square_le _ (fiberError_memLp hD.le hψ hb β hn u (hB hn u).2.1)).trans (hE hn u)
  have hs : (Real.sqrt C * Real.exp (-(c / 2) * n)) ^ 2 = C * Real.exp (-c * n) := by
    rw [mul_pow, Real.sq_sqrt hC.le, pow_two, ← Real.exp_add]
    congr 2
    ring
  have hp : 0 ≤ Real.sqrt C * Real.exp (-(c / 2) * n) := by positivity
  nlinarith

end HotSpots.CoreNormalization
