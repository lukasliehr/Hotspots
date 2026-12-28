import HotSpots.Core.Statistics.ExponentialMomentAlgebra

/-! Exponential integrability gives a uniform mean bound and an integrable centered remainder. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace HotSpots.ExponentialMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def centered (X : Ω → ℝ) (μ : Measure Ω) (ω : Ω) : ℝ := X ω - ∫ z, X z ∂μ

theorem abs_le_exp_div {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |x| ≤ Real.exp (a * |x|) / a := by
  apply (le_div_iff₀ ha).mpr
  have h := Real.pow_div_factorial_le_exp (a * |x|) (by positivity : 0 ≤ a * |x|) 1
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_comm] using h

omit [IsProbabilityMeasure μ] in
theorem integrable_of_exp_abs {X : Ω → ℝ} (hX : AEMeasurable X μ) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun ω => Real.exp (a * |X ω|)) μ) : Integrable X μ := by
  apply (he.div_const a).mono' hX.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => abs_le_exp_div ha (X ω)

omit [IsProbabilityMeasure μ] in
theorem mean_abs_bound {X : Ω → ℝ} (hX : AEMeasurable X μ) {a B : ℝ} (ha : 0 < a)
    (he : Integrable (fun ω => Real.exp (a * |X ω|)) μ)
    (hB : (∫ ω, Real.exp (a * |X ω|) ∂μ) ≤ B) : |∫ ω, X ω ∂μ| ≤ B / a := by
  have hi := integrable_of_exp_abs hX ha he
  calc
    _ ≤ ∫ ω, |X ω| ∂μ := norm_integral_le_integral_norm X
    _ ≤ ∫ ω, Real.exp (a * |X ω|) / a ∂μ :=
      integral_mono hi.norm (he.div_const a) (fun ω => abs_le_exp_div ha (X ω))
    _ = (∫ ω, Real.exp (a * |X ω|) ∂μ) / a := integral_div a _
    _ ≤ B / a := div_le_div_of_nonneg_right hB ha.le

theorem centered_integrable {X : Ω → ℝ} (hX : Integrable X μ) : Integrable (centered X μ) μ :=
  hX.sub (integrable_const _)

theorem centered_mean_zero {X : Ω → ℝ} (hX : Integrable X μ) :
    (∫ ω, centered X μ ω ∂μ) = 0 := by
  unfold centered
  rw [integral_sub hX (integrable_const _)]
  simp

def constant (a B : ℝ) : ℝ := remainderConstant a (B / a) * B

theorem constant_pos {a B : ℝ} (ha : 0 < a) (hB : 1 ≤ B) : 0 < constant a B := by
  exact mul_pos (remainderConstant_pos ha) (lt_of_lt_of_le (by norm_num) hB)

omit [IsProbabilityMeasure μ] in
theorem centered_abs_bound {X : Ω → ℝ} (hX : AEMeasurable X μ) {a B : ℝ} (ha : 0 < a)
    (he : Integrable (fun ω => Real.exp (a * |X ω|)) μ)
    (hB : (∫ ω, Real.exp (a * |X ω|) ∂μ) ≤ B) (ω : Ω) :
    |centered X μ ω| ≤ |X ω| + B / a := by
  have h : |centered X μ ω| ≤ |X ω| + |∫ z, X z ∂μ| := by
    simpa only [centered, Real.norm_eq_abs] using norm_sub_le (X ω) (∫ z, X z ∂μ)
  exact h.trans (add_le_add le_rfl (mean_abs_bound hX ha he hB))

omit [IsProbabilityMeasure μ] in
theorem centered_remainder_integrable_and_bound {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {a B : ℝ} (ha : 0 < a) (hB₁ : 1 ≤ B)
    (he : Integrable (fun ω => Real.exp (a * |X ω|)) μ)
    (hB : (∫ ω, Real.exp (a * |X ω|) ∂μ) ≤ B) :
    Integrable (fun ω => centered X μ ω ^ 2 * Real.exp (a / 2 * |centered X μ ω|)) μ ∧
    (∫ ω, centered X μ ω ^ 2 * Real.exp (a / 2 * |centered X μ ω|) ∂μ) ≤ constant a B := by
  have hc : 0 ≤ B / a := div_nonneg (le_trans (by norm_num) hB₁) ha.le
  have hpoint (ω : Ω) := centered_remainder_bound ha hc (centered_abs_bound hX ha he hB ω)
  have hZ : AEMeasurable (centered X μ) μ := hX.sub_const _
  have hm : AEStronglyMeasurable
      (fun ω => centered X μ ω ^ 2 * Real.exp (a / 2 * |centered X μ ω|)) μ := by fun_prop
  have hi : Integrable (fun ω => centered X μ ω ^ 2 * Real.exp (a / 2 * |centered X μ ω|)) μ := by
    apply (he.const_mul (remainderConstant a (B / a))).mono' hm
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpoint ω
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, remainderConstant a (B / a) * Real.exp (a * |X ω|) ∂μ :=
      integral_mono hi (he.const_mul _) hpoint
    _ = remainderConstant a (B / a) * (∫ ω, Real.exp (a * |X ω|) ∂μ) := integral_const_mul _ _
    _ ≤ constant a B := mul_le_mul_of_nonneg_left hB (remainderConstant_pos ha).le

end HotSpots.ExponentialMoment
