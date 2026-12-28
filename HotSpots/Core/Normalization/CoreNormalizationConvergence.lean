import HotSpots.Core.Normalization.CoreNormalizationUniformUpper

/-! Uniform convergence of the stipulated coefficient and the one-sided core profile error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology NNReal ContDiff
namespace HotSpots.CoreNormalization
open Cylinder CoreCold CoreParameter

theorem exists_normalization_error {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 ≤ r n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
        ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
          |coefficient hD.le (hsmooth.of_le (by simp)) hb β hn u - 1| ≤ r n ∧
          ∀ z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
            u.value z ≤ CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) + r n := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  obtain ⟨r, hr, hbound⟩ := exists_uniform_heat_error hsmooth hcompact hβ hneg hb hD hconv
  obtain ⟨C, c, hC, hc, hupper⟩ := coefficient_upper_exponential hsmooth hcompact hβ hneg hb hD hconv
  refine ⟨fun n => |r n| + C * Real.exp (-c * n), ?_, fun n => by positivity, ?_⟩
  · simpa only [abs_zero, add_zero] using hr.abs.add (CoreMass.exponential_tendsto C hc)
  filter_upwards [hbound, hupper] with n hl hu
  intro hn u
  have hlow := (hl hn u).1
  have hhigh := hu hn u
  have hr0 := abs_nonneg (r n)
  have hre := le_abs_self (r n)
  have hm0 : 0 ≤ C * Real.exp (-c * n) := by positivity
  constructor
  · apply abs_le.mpr
    constructor <;> linarith
  · intro z hz
    have hp := CoreMixed.profile_bounds IntervalBaseline.length_pos (D / n) (closure_axial_mem hz)
    have hcoef := mul_le_mul_of_nonneg_right hhigh hp.1
    have hsmall := mul_le_mul_of_nonneg_left hp.2 hm0
    have hbnd := (hl hn u).2 z hz
    nlinarith only [hcoef, hsmall, hbnd, hre]

end HotSpots.CoreNormalization
