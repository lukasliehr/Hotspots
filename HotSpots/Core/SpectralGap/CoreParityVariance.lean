import HotSpots.Core.SpectralGap.CoreParityWeights
import HotSpots.Core.SpectralGap.CylinderAnisotropicFormGap

/-! The actual half-core graph satisfies the precise gap used by the parity theorem. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace HotSpots.CoreParity

open Cylinder WeightedSobolev

def varianceScale (ψ : ℝ → ℝ) (β b : ℝ) : ℝ :=
  16 * (CoreParameter.K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2

theorem varianceScale_nonneg (ψ : ℝ → ℝ) (β b : ℝ) : 0 ≤ varianceScale ψ β b := by
  unfold varianceScale
  positivity

theorem firstConstant_nonneg (ψ : ℝ → ℝ) (β : ℝ) {b : ℝ} (hb : 2 ≤ b) :
    0 ≤ CoreParameter.K₁ ψ β GaussianStatistics.baselineExcess b := by
  have h := sub_nonneg.mpr hb
  unfold CoreParameter.K₁ CoreParameter.firstConstant
  positivity

variable {D b : ℝ} (hD : 0 < D) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
  (hcompact : HasCompactSupport ψ) (hb : 2 ≤ b) (β : ℝ)

include hcompact

theorem half_form_gap {n : ℕ} (hn : 0 < n) (htwo : 2 ≤ n)
    (hd : 0 < CoreMarginal.denominator (varianceScale ψ β b) n)
    (hg : 0 < gap D (varianceScale ψ β b) n)
    (u : graph (halfProbability hD (hψ.of_le (by simp)) hb β hn)) :
    gap D (varianceScale ψ β b) n *
      ‖FiniteMean.center (halfProbability hD (hψ.of_le (by simp)) hb β hn).measure
        (scalarMap (halfProbability hD (hψ.of_le (by simp)) hb β hn) u)‖ ^ 2 ≤
      energy (halfProbability hD (hψ.of_le (by simp)) hb β hn) u u := by
  let W := halfProbability hD (hψ.of_le (by simp)) hb β hn
  have hgrad : ∀ y ∈ ball (0 : Space n) (2 * Real.sqrt n),
      ‖gradient (CoreParameter.parameter ψ β GaussianStatistics.baselineExcess b) y‖ ≤
        CoreParameter.K₁ ψ β GaussianStatistics.baselineExcess b / Real.sqrt n := by
    intro y hy
    apply (CoreParameter.cutoff_bounds hψ hcompact β GaussianStatistics.baselineExcess hb n hn).2.2.1 y
    have hy' : ‖y‖ < 2 * Real.sqrt n := by simpa only [mem_ball, dist_zero_right] using hy
    linarith [Real.sqrt_nonneg (n : ℝ)]
  have hv := CoreVariance.poincare htwo hD
    (CoreParameter.contDiff (hψ.of_le (by simp)) β GaussianStatistics.baselineExcess b).contDiffOn
    (fun y _ => CoreMixed.parameterFamily_range ψ β hb n y) (firstConstant_nonneg ψ β hb)
    hgrad hd (hasH1Gradient W u)
  rw [← halfProbability_measure hD (hψ.of_le (by simp)) hb β hn] at hv
  exact anisotropic_form_gap W (inv_pos.mp hg) u hv

theorem eventual_gap_conditions (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂ProbabilityTheory.gaussianReal 0 (1 / 2)) ≤ -β) :
    ∀ᶠ n in atTop, 2 ≤ n ∧
      0 < CoreMarginal.denominator (varianceScale ψ β b) n ∧
      0 < gap D (varianceScale ψ β b) n ∧
      CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n < gap D (varianceScale ψ β b) n := by
  have hv := (CoreMixed.core_asymptotics hD.le (hψ.of_le (by simp)) hb β hcompact hβ hneg).2
  have hgap := hv.eventually_lt (gap_tendsto D (varianceScale_nonneg ψ β b)) limitingGap_gt_mixed
  exact (eventually_ge_atTop 2).and
    ((CoreMarginal.denominator_eventually_pos (varianceScale_nonneg ψ β b)).and
      ((gap_eventually_pos D (varianceScale_nonneg ψ β b)).and hgap))

end HotSpots.CoreParity
