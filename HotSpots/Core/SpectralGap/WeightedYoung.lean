import HotSpots.Core.SpectralGap.QuadraticOperatorBounds

/-! The weighted quadratic triangle inequality with a freely chosen
positive parameter. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots

theorem norm_sub_sq_le_weighted {E : Type*} [NormedAddCommGroup E]
    (u v : E) {s : ℝ} (hs : 0 < s) :
    ‖u - v‖ ^ 2 ≤ (1 + s) * ‖u‖ ^ 2 + (1 + s⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  have he : s * ((1 + s) * ‖u‖ ^ 2 + (1 + s⁻¹) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2) =
      (s * ‖u‖ - ‖v‖) ^ 2 := by
    field_simp [hs.ne']
    ring
  have hnonneg : 0 ≤ (1 + s) * ‖u‖ ^ 2 + (1 + s⁻¹) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 := by
    apply nonneg_of_mul_nonneg_left _ hs
    rw [mul_comm _ s, he]
    exact sq_nonneg _
  linarith

end HotSpots
