import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-! The supporting-gradient inequality follows from the right-hand secant
slopes along a segment and their derivative limit. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.ConvexExhaustion

variable {d : ℕ} {q : Space d → ℝ}

theorem supporting_gradient (hc : ConvexOn ℝ univ q) (hd : Differentiable ℝ q) (x y : Space d) :
    q x + inner ℝ (gradient q x) (y - x) ≤ q y := by
  have hline : HasDerivAt (fun t : ℝ => q (AffineMap.lineMap x y t)) ((fderiv ℝ q x) (y - x)) (0 : ℝ) := by
    have hf : HasFDerivAt q (fderiv ℝ q x) (AffineMap.lineMap x y (0 : ℝ)) := by
      simpa only [AffineMap.lineMap_apply_zero] using (hd x).hasFDerivAt
    exact hf.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have hconv : ConvexOn ℝ univ (fun t : ℝ => q (AffineMap.lineMap x y t)) := by
    change ConvexOn ℝ ((AffineMap.lineMap x y : ℝ →ᵃ[ℝ] Space d) ⁻¹' univ)
      (q ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] Space d))
    exact hc.comp_affineMap (AffineMap.lineMap x y)
  have h := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hline
  simp only [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, div_one] at h
  rw [inner_gradient_left]
  linarith

theorem level_gradient_nonzero (hc : ConvexOn ℝ univ q) (hd : Differentiable ℝ q)
    {c : ℝ} (h0 : q 0 < c) {x : Space d} (hx : q x = c) : gradient q x ≠ 0 := by
  have h := supporting_gradient hc hd x 0
  intro hz
  rw [hz, inner_zero_left, add_zero, hx] at h
  exact (not_le_of_gt h0) h

end HotSpots.ConvexExhaustion
