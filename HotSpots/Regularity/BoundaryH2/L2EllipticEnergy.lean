import HotSpots.Regularity.BoundaryH2.L2RawEstimates
import HotSpots.Regularity.BoundaryH2.EllipticDifferenceAlgebra

/-! Integrated coercivity and all three cross terms in the actual
difference-quotient energy identity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Raw
variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : α → E →L[ℝ] E} {P B V : α → E} {κ C : ℝ}

theorem operator_size_le (hA : AEStronglyMeasurable A μ) (hP : MemLp P 2 μ)
    (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) :
    size μ (fun x => A x (P x)) ≤ C * size μ P := by
  apply size_le_mul hP (operator_memLp hA hP hb) hC
  filter_upwards [hb] with x hx
  exact ((A x).le_opNorm (P x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem integral_coercive (hA : AEStronglyMeasurable A μ) (hP : MemLp P 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (he : ∀ᵐ x ∂μ, ∀ z : E, κ * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z) :
    κ * size μ P ^ 2 ≤ ∫ x, inner ℝ (A x (P x)) (P x) ∂μ := by
  rw [size_sq hP, ← integral_const_mul]
  apply integral_mono_ae (hP.norm.integrable_sq.const_mul κ)
    (integrable_inner (operator_memLp hA hP hb) hP)
  filter_upwards [he] with x hx
  exact hx (P x)

theorem integral_energy_lower (hA : AEStronglyMeasurable A μ)
    (hP : MemLp P 2 μ) (hB : MemLp B 2 μ) (hV : MemLp V 2 μ)
    (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (he : ∀ᵐ x ∂μ, ∀ z : E, κ * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z) :
    κ * size μ P ^ 2 ≤
      (∫ x, inner ℝ (A x (P x) + B x) (P x + V x) ∂μ) +
        C * size μ P * size μ V + size μ B * size μ P + size μ B * size μ V := by
  have hAP := operator_memLp hA hP hb
  have hAP_P := integrable_inner hAP hP
  have hAP_V := integrable_inner hAP hV
  have hB_P := integrable_inner hB hP
  have hB_V := integrable_inner hB hV
  have hpr := integral_coercive hA hP hb he
  have h₁ := (integral_inner_le hAP hV).trans
    (mul_le_mul_of_nonneg_right (operator_size_le hA hP hC hb) (size_nonneg V))
  have h₂ := integral_inner_le hB hP
  have h₃ := integral_inner_le hB hV
  have hl₁ := neg_abs_le (∫ x, inner ℝ (A x (P x)) (V x) ∂μ)
  have hl₂ := neg_abs_le (∫ x, inner ℝ (B x) (P x) ∂μ)
  have hl₃ := neg_abs_le (∫ x, inner ℝ (B x) (V x) ∂μ)
  have hs := integral_add (hAP_P.add hB_P) (hAP_V.add hB_V)
  have hs₁ := integral_add hAP_P hB_P
  have hs₂ := integral_add hAP_V hB_V
  simp only [Pi.add_apply] at hs hs₁ hs₂
  simp only [inner_add_left, inner_add_right]
  rw [hs, hs₁, hs₂]
  linarith

end HotSpots.L2Raw
