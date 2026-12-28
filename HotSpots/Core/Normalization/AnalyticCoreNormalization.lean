import HotSpots.Core.Normalization.CoreNormalizationGaussianFace
import HotSpots.Core.Normalization.ProductGaussianSetIntegral

/-! All three conclusions of actual core normalization: coefficient, uniform upper profile, and Gaussian face averages. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology NNReal ContDiff
namespace HotSpots.CoreNormalization
open Cylinder CoreCold CoreParameter

theorem normalization {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1, (∫ r, ψ r ∂gaussianReal 0 v) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    (∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 ≤ r n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
        ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
          |coefficient hD.le (hsmooth.of_le (by simp)) hb β hn u - 1| ≤ r n ∧
          ∀ z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
            u.value z ≤ CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) + r n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
      ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1,
        |(∫ y in ball (0 : Space n) (2 * Real.sqrt n), u.value (point n (4, y))
          ∂ProductGaussian.probability n v) - 1| < ε) := by
  refine ⟨exists_normalization_error hsmooth hcompact hβ (hneg (1 / 2) (by norm_num)) hb hD hconv, ?_⟩
  intro ε hε
  filter_upwards [gaussian_face_uniform_convergence hsmooth hcompact hβ hneg hb hD hconv ε hε] with n hh
  intro hn u v hv
  rw [ProductGaussian.setIntegral_density (ne_of_gt (lt_of_lt_of_le (by norm_num) hv.1)) measurableSet_ball]
  exact hh hn u v hv

end HotSpots.CoreNormalization
