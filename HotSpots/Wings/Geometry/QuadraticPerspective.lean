import HotSpots.Heat.Approximation.CompactConvexExtension

/-! Convexity of a quadratic over a positive concave denominator, proved by square completion. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.QuadraticPerspective

def value (z r : ℝ) : ℝ := z ^ 2 / (2 * r)

theorem minorant_le {r : ℝ} (hr : 0 < r) (z ξ : ℝ) :
    ξ * z - ξ ^ 2 / 2 * r ≤ value z r := by
  unfold value
  apply (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
  nlinarith [sq_nonneg (z - ξ * r)]

theorem minorant_eq {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    value z r = (z / r) * z - (z / r) ^ 2 / 2 * r := by
  unfold value
  field_simp
  ring

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {S : Set E} {f r : E → ℝ}

theorem minorant_convex (hf : ConvexOn ℝ S f) (hr : ConcaveOn ℝ S r)
    {ξ : ℝ} (hξ : 0 ≤ ξ) : ConvexOn ℝ S (fun x => ξ * f x - ξ ^ 2 / 2 * r x) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hξ
  have h₂ := mul_le_mul_of_nonneg_left (hr.2 hx hy ha hb hab)
    (div_nonneg (sq_nonneg ξ) (by norm_num : (0 : ℝ) ≤ 2))
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  nlinarith

theorem convex (hf : ConvexOn ℝ S f) (hr : ConcaveOn ℝ S r)
    (hfpos : ∀ x ∈ S, 0 ≤ f x) (hrpos : ∀ x ∈ S, 0 < r x) :
    ConvexOn ℝ S (fun x => value (f x) (r x)) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := hf.1 hx hy ha hb hab
  let ξ := f (a • x + b • y) / r (a • x + b • y)
  have hξ : 0 ≤ ξ := div_nonneg (hfpos _ hc) (hrpos _ hc).le
  have h := (minorant_convex hf hr hξ).2 hx hy ha hb hab
  calc
    _ = ξ * f (a • x + b • y) - ξ ^ 2 / 2 * r (a • x + b • y) :=
      minorant_eq (hrpos _ hc).ne' _
    _ ≤ a • (ξ * f x - ξ ^ 2 / 2 * r x) + b • (ξ * f y - ξ ^ 2 / 2 * r y) := h
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (minorant_le (hrpos x hx) (f x) ξ) ha)
      (mul_le_mul_of_nonneg_left (minorant_le (hrpos y hy) (f y) ξ) hb)

end HotSpots.QuadraticPerspective
