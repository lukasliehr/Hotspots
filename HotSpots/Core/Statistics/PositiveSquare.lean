import HotSpots.Core.Statistics.ScalarClipping

/-! Squaring the positive part has a classical derivative even at zero. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots

def positiveSquare (x : ℝ) : ℝ := max x 0 ^ 2

theorem positiveSquare_hasDerivAt_zero : HasDerivAt positiveSquare 0 0 := by
  have hl : HasDerivWithinAt positiveSquare 0 (Iic 0) 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
    · intro x hx
      change x ≤ 0 at hx
      simp [positiveSquare, max_eq_right hx]
    · simp [positiveSquare]
  have hr : HasDerivWithinAt positiveSquare 0 (Ici 0) 0 := by
    have h : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
    apply h.hasDerivWithinAt.congr
    · intro x hx
      change 0 ≤ x at hx
      simp [positiveSquare, max_eq_left hx]
    · simp [positiveSquare]
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr

theorem positiveSquare_hasDerivAt (x : ℝ) : HasDerivAt positiveSquare (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    exact Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy => by
      simp [positiveSquare, max_eq_right hy.le]
  · simpa using positiveSquare_hasDerivAt_zero
  · rw [max_eq_left hx.le]
    have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy => by
      simp [positiveSquare, max_eq_left hy.le]

theorem positiveSquare_deriv : deriv positiveSquare = fun x => 2 * max x 0 :=
  funext fun x => (positiveSquare_hasDerivAt x).deriv

theorem positiveSquare_contDiff : ContDiff ℝ 1 positiveSquare := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (positiveSquare_hasDerivAt x).differentiableAt, ?_⟩
  rw [positiveSquare_deriv]
  fun_prop

end HotSpots
