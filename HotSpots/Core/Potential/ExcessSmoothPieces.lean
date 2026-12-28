import HotSpots.Core.Statistics.ExcessRegularity

/-! The excess is locally a polynomial away from its two scalar breakpoints. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.Clipping

theorem excess_left {r : ℝ} (hr : r ≤ -1) : excess r = (r + 1) ^ 2 := by
  rw [excess_eq_positiveSquare]
  simp only [positiveSquare, max_eq_right (by linarith : r - 1 ≤ 0), zero_pow (by decide : 2 ≠ 0),
    max_eq_left (by linarith : 0 ≤ -r - 1), zero_add]
  ring

theorem excess_middle {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) : excess r = 0 := by
  rw [excess_eq_positiveSquare]
  simp [positiveSquare, max_eq_right (by linarith [hr.2] : r - 1 ≤ 0),
    max_eq_right (by linarith [hr.1] : -r - 1 ≤ 0)]

theorem excess_right {r : ℝ} (hr : 1 ≤ r) : excess r = (r - 1) ^ 2 := by
  rw [excess_eq_positiveSquare]
  simp [positiveSquare, max_eq_left (by linarith : 0 ≤ r - 1),
    max_eq_right (by linarith : -r - 1 ≤ 0)]

theorem excess_contDiffAt {x : ℝ} (hm : x ≠ -1) (hp : x ≠ 1) : ContDiffAt ℝ ∞ excess x := by
  by_cases hl : x < -1
  · apply (show ContDiff ℝ ∞ (fun r : ℝ => (r + 1) ^ 2) by fun_prop).contDiffAt.congr_of_eventuallyEq
    exact Filter.Eventually.mono (Iio_mem_nhds hl) fun r hr => excess_left hr.le
  · by_cases hr : 1 < x
    · apply (show ContDiff ℝ ∞ (fun r : ℝ => (r - 1) ^ 2) by fun_prop).contDiffAt.congr_of_eventuallyEq
      exact Filter.Eventually.mono (Ioi_mem_nhds hr) fun r hr => excess_right hr.le
    · have hx : x ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hm), lt_of_le_of_ne (le_of_not_gt hr) hp⟩
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun r hr => excess_middle ⟨hr.1.le, hr.2.le⟩

end HotSpots.Clipping
