import HotSpots.Core.Detector.DetectorBump

/-! Exact pointwise formulas for the actual detector composed with scalar clipping. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Detector

theorem zero_of_outside {w : ℝ → ℝ} {a x : ℝ} (hs : tsupport w ⊆ Ioo (0 : ℝ) a)
    (hx : x ∉ Ioo (0 : ℝ) a) : w x = 0 := by
  by_contra h
  exact hx (hs (subset_tsupport _ h))

theorem zero_of_nonpos {w : ℝ → ℝ} {a x : ℝ} (hs : tsupport w ⊆ Ioo (0 : ℝ) a)
    (hx : x ≤ 0) : w x = 0 := zero_of_outside hs (by intro h; linarith [h.1])

theorem zero_of_ge {w : ℝ → ℝ} {a x : ℝ} (hs : tsupport w ⊆ Ioo (0 : ℝ) a)
    (hx : a ≤ x) : w x = 0 := zero_of_outside hs (by intro h; linarith [h.2])

theorem scalar_left_le {α r : ℝ} (hα : 0 ≤ α) (hr : r ≤ -1) : Clipping.scalar α r ≤ -1 := by
  rw [Clipping.scalar_left α hr]
  have h := mul_nonpos_of_nonneg_of_nonpos hα (by linarith : r + 1 ≤ 0)
  nlinarith

theorem scalar_right_ge {α r : ℝ} (hα : 0 ≤ α) (hr : 1 ≤ r) : 1 ≤ Clipping.scalar α r := by
  rw [Clipping.scalar_right α hr]
  have h := mul_nonneg hα (sub_nonneg.mpr hr)
  nlinarith

theorem scalar_le_one {α r : ℝ} (hα : 0 ≤ α) (hr : r ≤ 1) : Clipping.scalar α r ≤ 1 := by
  by_cases hl : r ≤ -1
  · exact (scalar_left_le hα hl).trans (by norm_num)
  · rw [Clipping.scalar_middle α ⟨le_of_not_ge hl, hr⟩]
    exact hr

theorem outer_clip_identity {w : ℝ → ℝ} {a α : ℝ} (hs : tsupport w ⊆ Ioo (0 : ℝ) a)
    (hα : 0 ≤ α) (r : ℝ) : w (Clipping.scalar α r - 1) = w (α * (r - 1)) := by
  by_cases hr : 1 ≤ r
  · rw [Clipping.scalar_right α hr]
    congr 1
    ring
  · rw [zero_of_nonpos hs (sub_nonpos.mpr (scalar_le_one hα (le_of_not_ge hr))),
      zero_of_nonpos hs (mul_nonpos_of_nonneg_of_nonpos hα (by linarith))]

theorem inner_clip_identity {w : ℝ → ℝ} {a α : ℝ} (hs : tsupport w ⊆ Ioo (0 : ℝ) a)
    (ha : a < 1 / 2) (hα : 0 ≤ α) (r : ℝ) : w (1 - Clipping.scalar α r) = w (1 - r) := by
  by_cases hl : r ≤ -1
  · have h := scalar_left_le hα hl
    rw [zero_of_ge hs (by linarith : a ≤ 1 - Clipping.scalar α r),
      zero_of_ge hs (by linarith : a ≤ 1 - r)]
  · by_cases hr : 1 ≤ r
    · rw [zero_of_nonpos hs (sub_nonpos.mpr (scalar_right_ge hα hr)),
        zero_of_nonpos hs (sub_nonpos.mpr hr)]
    · rw [Clipping.scalar_middle α ⟨le_of_not_ge hl, le_of_not_ge hr⟩]

theorem antisymmetric_clip_identity {w : ℝ → ℝ} {a α : ℝ}
    (hs : tsupport w ⊆ Ioo (0 : ℝ) a) (ha : a < 1 / 2) (hα : 0 ≤ α) (r : ℝ) :
    antisymmetric w (Clipping.scalar α r) = w (α * (r - 1)) - w (1 - r) := by
  rw [antisymmetric, outer_clip_identity hs hα, inner_clip_identity hs ha hα]

end HotSpots.Detector
