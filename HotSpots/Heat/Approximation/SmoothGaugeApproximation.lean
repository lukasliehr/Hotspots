import HotSpots.Heat.Approximation.ConvexGauge
import HotSpots.Heat.Approximation.SmoothConvexPotential

/-! The explicit smoothing scale and defining functions for convex exhaustion. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped NNReal Topology ContDiff

namespace HotSpots.ConvexExhaustion

def scale (j : ℕ) : ℝ := (8 * ((j : ℝ) + 1))⁻¹

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_le_eighth (j : ℕ) : scale j ≤ 1 / 8 := by
  unfold scale
  rw [one_div]
  apply (inv_le_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 8)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 8 : ℝ)
  convert ht using 1
  · ext j
    simp [scale, mul_inv_rev, div_eq_mul_inv, mul_comm]
  · norm_num

variable {d : ℕ} (D : Set (Space d)) {r : ℝ≥0} (hr : 0 < r)

def smoothedGauge (j : ℕ) : Space d → ℝ :=
  ConvexPotential.smooth (gauge D) (mul_pos (show (0 : ℝ) < r from hr) (scale_pos j))

def defining (j : ℕ) (x : Space d) : ℝ := smoothedGauge D hr j x + scale j * ‖x‖ ^ 2

def level (j : ℕ) : ℝ := 1 - 2 * scale j

theorem smoothedGauge_properties (hc : Convex ℝ D) (hinner : ball (0 : Space d) r ⊆ D) (j : ℕ) :
    ContDiff ℝ ∞ (smoothedGauge D hr j) ∧ ConvexOn ℝ univ (smoothedGauge D hr j) ∧
      ∀ x, |smoothedGauge D hr j x - gauge D x| ≤ scale j := by
  have hp := ConvexPotential.smooth_properties (gauge_lipschitz hc hr hinner)
    (gauge_convex hc hr hinner) (mul_pos (show (0 : ℝ) < r from hr) (scale_pos j))
  refine ⟨hp.1, hp.2.1, fun x => ?_⟩
  have he : ((r⁻¹ : ℝ≥0) : ℝ) * ((r : ℝ) * scale j) = scale j := by
    rw [NNReal.coe_inv, ← mul_assoc, inv_mul_cancel₀ (show (r : ℝ) ≠ 0 from ne_of_gt hr), one_mul]
  simpa only [smoothedGauge, he] using hp.2.2.2 x

end HotSpots.ConvexExhaustion
