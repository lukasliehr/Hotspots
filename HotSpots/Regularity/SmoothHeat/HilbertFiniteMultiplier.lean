import HotSpots.Heat.Semigroup.BoundedDiagonal

/-! Exact finite Parseval estimates. The multiplier bound depends only on
its supremum and the actual coefficient tail, not the number of modes. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Spectral
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ι ℝ H)

theorem finite_norm_sq (S : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ S, c i • b i‖ ^ 2 = ∑ i ∈ S, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  simp only [starRingEnd_apply, star_trivial, ← pow_two]

theorem finite_multiplier_norm_sq (S : Finset ι) (c a : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i ∈ S, ‖a i‖ ≤ C) :
    ‖∑ i ∈ S, (a i * c i) • b i‖ ^ 2 ≤ C ^ 2 * ∑ i ∈ S, (c i) ^ 2 := by
  rw [finite_norm_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [ha i hi, norm_nonneg (a i), Real.norm_eq_abs (a i), sq_abs (a i)]) (sq_nonneg _)

theorem finite_multiplier_norm_le (S : Finset ι) (c a : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i ∈ S, ‖a i‖ ≤ C) :
    ‖∑ i ∈ S, (a i * c i) • b i‖ ≤ C * Real.sqrt (∑ i ∈ S, (c i) ^ 2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact finite_multiplier_norm_sq b S c a hC ha

theorem finite_multiplier_norm_le_input (S : Finset ι) (f : H) (a : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i ∈ S, ‖a i‖ ≤ C) :
    ‖∑ i ∈ S, (a i * inner ℝ f (b i)) • b i‖ ≤ C * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  apply (finite_multiplier_norm_sq b S _ a hC ha).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  simpa only [real_inner_comm f (b _), Real.norm_eq_abs, sq_abs] using
    b.orthonormal.sum_inner_products_le (s := S) f

end HotSpots.Spectral
