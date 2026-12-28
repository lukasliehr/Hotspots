import HotSpots.Core.Potential.FiniteExceptionConvexity

/-! A concrete conversion from convexity on affine line segments to convexity on a set. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem affine_segment_eq (x y : E) {a b : ℝ} (hab : a + b = 1) :
    x + b • (y - x) = a • x + b • y := by
  have ha : a = 1 - b := by linarith
  rw [ha, sub_smul, one_smul, smul_sub]
  abel

theorem convexOn_of_affine_segments {D : Set E} (hD : Convex ℝ D) {f : E → ℝ}
    (hf : ∀ x ∈ D, ∀ v : E, (∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ D) →
      ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => f (x + t • v))) : ConvexOn ℝ D f := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ D := by
    intro t ht
    rw [affine_segment_eq x y (show (1 - t) + t = 1 by ring)]
    exact hD hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have h := (hf x hx (y - x) hpath).2
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
    add_sub_cancel] at h
  rw [affine_segment_eq x y hab] at h
  exact h

end HotSpots
