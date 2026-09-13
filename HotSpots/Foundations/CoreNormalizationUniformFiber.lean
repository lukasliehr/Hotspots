import HotSpots.Foundations.CoreNormalizationCoefficientBounds

/-! The actual fiber errors have a common bound and common transverse Lipschitz constant. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

theorem fiberError_bounds {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {y : Space n} (hy : y ∈ closedBall 0 (2 * Real.sqrt n)) :
    0 ≤ fiberError hD hψ hb β hn u y ∧
      fiberError hD hψ hb β hn u y ≤ 1 + coefficient hD hψ hb β hn u := by
  have hy' : y ∈ closure (ball (0 : Space n) (2 * Real.sqrt n)) := by
    rwa [closure_ball 0 (ProductGaussian.core_radius_pos hn).ne']
  refine ⟨fiberSup_nonneg IntervalBaseline.length_pos (error_continuous hD hψ hb β hn u) hy', ?_⟩
  obtain ⟨x, hx, he⟩ := fiberSup_attained IntervalBaseline.length_pos (error_continuous hD hψ hb β hn u) hy'
  change fiberSup 4 (error hD hψ hb β hn u) y ≤ _
  rw [← he]
  simp only [error, ProductCylinderWeight.cylinder_point_axial]
  have hu := normalizedCore_bounds hD hψ hb β hn u _ (point_mem_closure IntervalBaseline.length_pos hx hy')
  have hp := CoreMixed.profile_bounds IntervalBaseline.length_pos (D / n) hx
  have hc := coefficient_nonneg hD hψ hb β hn u
  have hmul := mul_le_mul_of_nonneg_left hp.2 hc
  have hpos := mul_nonneg hc hp.1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem fiberError_eventual_bounds {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        coefficient hD.le (hsmooth.of_le (by simp)) hb β hn u ∈ Icc 0 2 ∧
        (∀ y ∈ closedBall 0 (2 * Real.sqrt n),
          fiberError hD.le (hsmooth.of_le (by simp)) hb β hn u y ∈ Icc 0 3) ∧
        LipschitzOnWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩
          (fiberError hD.le (hsmooth.of_le (by simp)) hb β hn u) (closedBall 0 (2 * Real.sqrt n)) := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  obtain ⟨C, c, hC, hc, hcoef⟩ := coefficient_upper_exponential hsmooth hcompact hβ hneg hb hD hconv
  filter_upwards [hcoef, normalizedCore_eventual_bounds hsmooth hcompact hβ hneg hb hD hconv,
    (CoreMass.exponential_tendsto C hc).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hcoef hU hsmall
  intro hn u
  have hc2 : coefficient hD.le hψ hb β hn u ≤ 2 := by linarith [hcoef hn u]
  refine ⟨⟨coefficient_nonneg hD.le hψ hb β hn u, hc2⟩, ?_,
    fiberError_lipschitz hD.le hψ hb β hn u (hU hn u).2.1⟩
  intro y hy
  have hh := fiberError_bounds hD.le hψ hb β hn u hy
  exact ⟨hh.1, by linarith [hh.2]⟩

end HotSpots.CoreNormalization
