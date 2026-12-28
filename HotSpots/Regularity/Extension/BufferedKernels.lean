import HotSpots.Sobolev.Approximation.ProbabilityKernel

/-! Concrete smooth probability kernels whose support stays within a fixed
interior buffer at every index and whose radii decrease to zero. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.Mollification

def bufferedBump (d : ℕ) {b : ℝ} (hb : 0 < b) (j : ℕ) : ContDiffBump (0 : Space d) where
  rIn := (b / 4) * (1 / 2 : ℝ) ^ j
  rOut := (b / 2) * (1 / 2 : ℝ) ^ j
  rIn_pos := mul_pos (by linarith) (pow_pos (by norm_num) _)
  rIn_lt_rOut := mul_lt_mul_of_pos_right (by linarith) (pow_pos (by norm_num) _)

theorem bufferedBump_radius_le (d : ℕ) {b : ℝ} (hb : 0 < b) (j : ℕ) : (bufferedBump d hb j).rOut ≤ b := by
  change (b / 2) * (1 / 2 : ℝ) ^ j ≤ b
  have hp : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem bufferedBump_radius_tendsto (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun j => (bufferedBump d hb j).rOut) atTop (𝓝 0) := by
  have hp : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [bufferedBump, mul_zero] using! hp.const_mul (b / 2)

end HotSpots.Mollification
