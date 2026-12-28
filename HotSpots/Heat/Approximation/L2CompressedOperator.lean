import HotSpots.Heat.Approximation.L2RestrictionOperators

/-! Restriction, a smaller-space operator, and zero extension back. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Restriction

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ ν : Measure α} {S : Set α} (hS : MeasurableSet S) (hν : ν = μ.restrict S)

def compressed (A : Lp E 2 ν →L[ℝ] Lp E 2 ν) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (extendL hS hν).comp (A.comp (restrictL hS hν))

theorem compressed_apply (A : Lp E 2 ν →L[ℝ] Lp E 2 ν) (f : Lp E 2 μ) :
    compressed hS hν A f = extend hS hν (A (restrict hν f)) := rfl

theorem compressed_norm_le (A : Lp E 2 ν →L[ℝ] Lp E 2 ν) (f : Lp E 2 μ) :
    ‖compressed hS hν A f‖ ≤ ‖A‖ * ‖f‖ := by
  rw [compressed_apply, extend_norm]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (restrict_norm_le hν f) (norm_nonneg A))

theorem compressed_opNorm_le (A : Lp E 2 ν →L[ℝ] Lp E 2 ν) :
    ‖compressed hS hν A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (compressed_norm_le hS hν A)

/-- Positive powers cancel restriction after zero extension only on the smaller space. -/
theorem compressed_pow_positive (A : Lp E 2 ν →L[ℝ] Lp E 2 ν) (N : ℕ) :
    compressed hS hν A ^ (N + 1) = compressed hS hν (A ^ (N + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ' (compressed hS hν A) (N + 1), ih]
    apply ContinuousLinearMap.ext
    intro f
    rw [mul_apply_eq_comp, compressed_apply, compressed_apply, restrict_extend,
      compressed_apply, pow_succ' A (N + 1), mul_apply_eq_comp]

theorem compressed_sub (A B : Lp E 2 ν →L[ℝ] Lp E 2 ν) :
    compressed hS hν (A - B) = compressed hS hν A - compressed hS hν B := by
  apply ContinuousLinearMap.ext
  intro f
  change extendL hS hν (A (restrict hν f) - B (restrict hν f)) =
    extendL hS hν (A (restrict hν f)) - extendL hS hν (B (restrict hν f))
  exact map_sub (extendL hS hν) _ _

end HotSpots.L2Restriction
