import HotSpots.Foundations.CoreNormalizationFiberTail
import HotSpots.Foundations.IntervalGroundBounds

/-! Positivity and the sharp upper bound for the stipulated coefficient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

theorem coefficient_nonneg {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    0 ≤ coefficient hD hψ hb β hn u := by
  unfold coefficient
  apply div_nonneg _ (sq_nonneg _)
  rw [scalar_inner_integral]
  apply integral_nonneg_of_ae
  filter_upwards [referencePair_ae hD hψ hb β hn u, profileL2_ae D hn,
    (referenceWeight D hn).ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hf hp hz
  rw [hf, hp]
  exact mul_nonneg (normalizedCore_bounds hD hψ hb β hn u z (subset_closure hz)).1
    (CoreMixed.profile_bounds IntervalBaseline.length_pos (D / n) (Ioo_subset_Icc_self hz.1)).1

theorem coefficient_le_one_add_mean {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {L : ℝ≥0} (hL : LipschitzOnWith L u.value
      (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))))) :
    coefficient hD hψ hb β hn u ≤ 1 +
      ∫ y, fiberError hD hψ hb β hn u y ∂GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn) := by
  let μ := GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn)
  have hpoint : ∀ᵐ y ∂μ, coefficient hD hψ hb β hn u ≤ 1 + fiberError hD hψ hb β hn u y := by
    filter_upwards [GaussianBall.ae_mem_ball n hn (ProductGaussian.core_radius_pos hn)] with y hy
    have hfy := le_fiberSup IntervalBaseline.length_pos (error_continuous hD hψ hb β hn u)
      (subset_closure hy) (show (4 : ℝ) ∈ Icc 0 4 from ⟨by norm_num, le_rfl⟩)
    have hval : CoreMixed.profile IntervalBaseline.length_pos (D / n) 4 = 1 :=
      (IntervalPerturbation.ground IntervalBaseline.length_pos 2 (D / n)).normalized
    simp only [error, ProductCylinderWeight.cylinder_point_axial, hval, mul_one] at hfy
    have hub := (normalizedCore_bounds hD hψ hb β hn u _
      (point_mem_closure IntervalBaseline.length_pos (show (4 : ℝ) ∈ Icc 0 4 from ⟨by norm_num, le_rfl⟩)
        (subset_closure hy))).2
    have hh := (abs_le.mp hfy).1
    change -fiberError hD hψ hb β hn u y ≤ _ at hh
    linarith
  have hi : Integrable (fiberError hD hψ hb β hn u) μ :=
    (fiberError_memLp hD hψ hb β hn u hL).integrable (by norm_num)
  have hh := integral_mono_ae (integrable_const (coefficient hD hψ hb β hn u))
    ((integrable_const (1 : ℝ)).add hi) hpoint
  have hμ : μ.real univ = 1 := by simp [Measure.real]
  simpa only [Pi.add_apply, integral_add (integrable_const (1 : ℝ)) hi,
    integral_const, hμ, smul_eq_mul, one_mul] using hh

theorem coefficient_upper_exponential {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        coefficient hD.le (hsmooth.of_le (by simp)) hb β hn u ≤ 1 + C * Real.exp (-c * n) := by
  obtain ⟨C, c, hC, hc, hmean⟩ := fiberError_mean_exponential hsmooth hcompact hβ hneg hb hD hconv
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hmean, normalizedCore_eventual_bounds hsmooth hcompact hβ hneg hb hD hconv] with n hm hB
  intro hn u
  exact (coefficient_le_one_add_mean hD.le (hsmooth.of_le (by simp)) hb β hn u (hB hn u).2.1).trans
    (add_le_add le_rfl (hm hn u))

end HotSpots.CoreNormalization
