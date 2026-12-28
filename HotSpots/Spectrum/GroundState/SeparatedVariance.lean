import HotSpots.Sobolev.Compactness.FiniteMean

/-! Separated sets of values force a quantitative lower bound on variance. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteMean

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

theorem double_difference_integrable {f : α → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun y => ∫ x, (f x - f y) ^ 2 ∂μ) μ := by
  simp_rw [integral_sub_const_sq μ hf]
  exact ((integrable_const _).sub (((hf.integrable (by norm_num)).const_mul 2).mul_const _)).add
    (hf.integrable_sq.const_mul _)

theorem separated_sets_variance {f : α → ℝ} (hf : MemLp f 2 μ)
    (hm : μ.real univ ≠ 0) {A B : Set α} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    {a L : ℝ} (hL : 0 ≤ L) (ha : ∀ x ∈ A, f x = a) (hb : ∀ y ∈ B, a + L ≤ f y) :
    μ.real A * μ.real B * L ^ 2 ≤
      2 * μ.real univ * ∫ x, (f x - mean μ f) ^ 2 ∂μ := by
  have hi (y : α) : Integrable (fun x => (f x - f y) ^ 2) μ :=
    (hf.sub (memLp_const (f y))).integrable_sq
  have hinner (y : α) (hy : y ∈ B) : μ.real A * L ^ 2 ≤ ∫ x, (f x - f y) ^ 2 ∂μ := by
    calc
      _ = ∫ x in A, L ^ 2 ∂μ := by simp [smul_eq_mul]
      _ ≤ ∫ x in A, (f x - f y) ^ 2 ∂μ := by
        apply integral_mono_ae (integrable_const _) (hi y).restrict
        filter_upwards [ae_restrict_mem₀ hA] with x hx
        have hgap : L ≤ f y - f x := by rw [ha x hx]; linarith [hb y hy]
        nlinarith [sq_nonneg (f y - f x - L)]
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun x => sq_nonneg _) (hi y)
  have hdouble := double_difference_integrable μ hf
  have hnonneg : ∀ y, 0 ≤ ∫ x, (f x - f y) ^ 2 ∂μ :=
    fun y => integral_nonneg fun x => sq_nonneg _
  calc
    _ = ∫ y in B, μ.real A * L ^ 2 ∂μ := by simp [smul_eq_mul]; ring
    _ ≤ ∫ y in B, (∫ x, (f x - f y) ^ 2 ∂μ) ∂μ := by
      apply integral_mono_ae (integrable_const _) hdouble.restrict
      filter_upwards [ae_restrict_mem₀ hB] with y hy
      exact hinner y hy
    _ ≤ ∫ y, (∫ x, (f x - f y) ^ 2 ∂μ) ∂μ :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hnonneg) hdouble
    _ = _ := by
      rw [variance_identity μ hf hm]
      field_simp

end HotSpots.FiniteMean
