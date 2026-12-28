import HotSpots.Core.SpectralGap.CoreVarianceConstants
import HotSpots.Core.SpectralGap.CoreMixedDetector

/-! The precise limit of the half-core gap and strict separation from the actual mixed value. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots.CoreParity

def gap (D L : ℝ) (n : ℕ) : ℝ :=
  (max (CoreVariance.axialConstant D L n) (CoreVariance.transverseConstant L n))⁻¹

def limitingGap : ℝ := min CoreVariance.baseline 2

theorem limitingGap_pos : 0 < limitingGap := lt_min CoreVariance.baseline_pos (by norm_num)

theorem limitingGap_gt_mixed : IntervalBaseline.eigenvalue < limitingGap :=
  IntervalBaseline.eigenvalue_bounds.2

theorem inverse_max_limit : (max CoreVariance.baseline⁻¹ (1 / 2 : ℝ))⁻¹ = limitingGap := by
  rcases le_total CoreVariance.baseline 2 with h | h
  · have hi : (1 / 2 : ℝ) ≤ CoreVariance.baseline⁻¹ := by
      simpa using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) CoreVariance.baseline_pos).mpr h
    rw [max_eq_left hi, inv_inv, limitingGap, min_eq_left h]
  · have hi : CoreVariance.baseline⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa using (inv_le_inv₀ CoreVariance.baseline_pos (by norm_num : (0 : ℝ) < 2)).mpr h
    rw [max_eq_right hi, limitingGap, min_eq_right h]
    norm_num

theorem gap_tendsto (D : ℝ) {L : ℝ} (hL : 0 ≤ L) : Tendsto (gap D L) atTop (𝓝 limitingGap) := by
  change Tendsto (fun n => (max (CoreVariance.axialConstant D L n)
    (CoreVariance.transverseConstant L n))⁻¹) atTop (𝓝 limitingGap)
  have hp : 0 < max CoreVariance.baseline⁻¹ (1 / 2 : ℝ) :=
    (inv_pos.mpr CoreVariance.baseline_pos).trans_le (le_max_left _ _)
  have h := ((CoreVariance.axialConstant_tendsto D hL).max
    (CoreVariance.transverseConstant_tendsto hL)).inv₀ hp.ne'
  simpa only [inverse_max_limit] using h

theorem gap_eventually_pos (D : ℝ) {L : ℝ} (hL : 0 ≤ L) : ∀ᶠ n in atTop, 0 < gap D L n :=
  (gap_tendsto D hL).eventually (eventually_gt_nhds limitingGap_pos)

theorem detector_strict_gap {D L b δ : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (hb : 2 ≤ b)
    (astar : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, CoreMixed.detectorValue hD hb astar hδ n < gap D L n :=
  (CoreMixed.detectorValue_asymptotics hD hb astar hδ).2.eventually_lt (gap_tendsto D hL)
    limitingGap_gt_mixed

end HotSpots.CoreParity
