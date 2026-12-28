import HotSpots.Heat.Approximation.WeightedStepGeometry

/-! Relative comparison of the actual positive-step bilinear forms. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W V : Weight D) {δ : ℝ} (hδ : 0 ≤ δ)
  (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)

include hδ hclose in
theorem changeWeight_stepSize_comparison {h : ℝ} (hh : 0 ≤ h) (u : graph W) :
    (1 - δ) * stepSize W h u ^ 2 ≤ stepSize V h (changeWeight W V u) ^ 2 ∧
      stepSize V h (changeWeight W V u) ^ 2 ≤ (1 + δ) * stepSize W h u ^ 2 := by
  have hs := W.changeL2_square_comparison V hδ hclose (scalarMap W u)
  have hg := W.changeL2_square_comparison V hδ hclose (gradientMap W u)
  rw [stepSize_sq W hh, stepSize_sq V hh, changeWeight_scalar, changeWeight_gradient]
  constructor
  · calc
      _ = (1 - δ) * ‖scalarMap W u‖ ^ 2 + h * ((1 - δ) * ‖gradientMap W u‖ ^ 2) := by ring
      _ ≤ _ := add_le_add hs.1 (mul_le_mul_of_nonneg_left hg.1 hh)
  · calc
      _ ≤ (1 + δ) * ‖scalarMap W u‖ ^ 2 + h * ((1 + δ) * ‖gradientMap W u‖ ^ 2) :=
        add_le_add hs.2 (mul_le_mul_of_nonneg_left hg.2 hh)
      _ = _ := by ring

include hδ hclose in
theorem changeWeight_stepPair_error {h : ℝ} (hh : 0 ≤ h) (u v : graph W) :
    |stepPair V h (changeWeight W V u) (changeWeight W V v) - stepPair W h u v| ≤
      δ * stepSize W h u * stepSize W h v := by
  have hs := W.changeL2_inner_error V hδ hclose (scalarMap W u) (scalarMap W v)
  have hg := W.changeL2_inner_error V hδ hclose (gradientMap W u) (gradientMap W v)
  have hb : |stepPair V h (changeWeight W V u) (changeWeight W V v) - stepPair W h u v| ≤
      δ * (‖scalarMap W u‖ * ‖scalarMap W v‖ + h * ‖gradientMap W u‖ * ‖gradientMap W v‖) := by
    unfold stepPair energy
    rw [changeWeight_scalar, changeWeight_scalar, changeWeight_gradient, changeWeight_gradient]
    have he : inner ℝ (W.changeL2 V (scalarMap W u)) (W.changeL2 V (scalarMap W v)) +
        h * inner ℝ (W.changeL2 V (gradientMap W u)) (W.changeL2 V (gradientMap W v)) -
        (inner ℝ (scalarMap W u) (scalarMap W v) + h * inner ℝ (gradientMap W u) (gradientMap W v)) =
      (inner ℝ (W.changeL2 V (scalarMap W u)) (W.changeL2 V (scalarMap W v)) -
        inner ℝ (scalarMap W u) (scalarMap W v)) +
      h * (inner ℝ (W.changeL2 V (gradientMap W u)) (W.changeL2 V (gradientMap W v)) -
        inner ℝ (gradientMap W u) (gradientMap W v)) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hh]
    nlinarith [mul_le_mul_of_nonneg_left hg hh]
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left (stepSize_product_bound W hh u v) hδ])

end HotSpots.WeightedSobolev
