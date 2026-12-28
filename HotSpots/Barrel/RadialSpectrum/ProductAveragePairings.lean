import HotSpots.Barrel.Angular.ProductL2Projection

/-! Exact pairings and squared norms split into the fiber average and its
orthogonal remainder. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ProductAverage

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν]

theorem projection_inner (F G : Lp E 2 (μ.prod ν)) :
    inner ℝ (projection μ ν F) (projection μ ν G) =
      inner ℝ (averageMap μ ν F) (averageMap μ ν G) := by
  rw [projection_apply, lift_average_inner, projection_apply, average_lift]

theorem average_norm_square_split (F : Lp E 2 (μ.prod ν)) :
    ‖F‖ ^ 2 = ‖averageMap μ ν F‖ ^ 2 + ‖F - projection μ ν F‖ ^ 2 := by
  simpa only [projection_apply, liftMap_norm] using projection_norm_square_split μ ν F

theorem average_inner_split (F G : Lp E 2 (μ.prod ν)) :
    inner ℝ F G = inner ℝ (averageMap μ ν F) (averageMap μ ν G) +
      inner ℝ (F - projection μ ν F) (G - projection μ ν G) := by
  have hF : projection μ ν F + (F - projection μ ν F) = F := by abel
  have hG : projection μ ν G + (G - projection μ ν G) = G := by abel
  have hcross : inner ℝ (F - projection μ ν F) (projection μ ν G) = 0 := by
    rw [real_inner_comm]
    exact projection_orthogonal μ ν G F
  have h := congrArg₂ (inner ℝ) hF hG
  rw [inner_add_left, inner_add_right, inner_add_right, projection_orthogonal,
    hcross, add_zero, zero_add, projection_inner] at h
  exact h.symm

theorem average_inner_error (F G : Lp E 2 (μ.prod ν)) :
    |inner ℝ (averageMap μ ν F) (averageMap μ ν G) - inner ℝ F G| ≤
      ‖F - projection μ ν F‖ * ‖G - projection μ ν G‖ := by
  rw [average_inner_split, sub_add_cancel_left, abs_neg]
  exact abs_real_inner_le_norm _ _

end HotSpots.ProductAverage
