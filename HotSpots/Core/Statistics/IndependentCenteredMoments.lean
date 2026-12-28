import HotSpots.Core.Statistics.CenteredMomentBound

/-! Uniform centered MGF estimates for independent variables with different laws. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace HotSpots.ExponentialMoment

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem centered_independent {X : ι → Ω → ℝ} (hX : iIndepFun X μ) :
    iIndepFun (fun i => centered (X i) μ) μ :=
  hX.comp (fun i r => r - ∫ ω, X i ω ∂μ) (fun _ => measurable_id.sub_const _)

theorem sum_mgf_bound {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {a B : ℝ} (ha : 0 < a) (hB₁ : 1 ≤ B) (s : Finset ι)
    (he : ∀ i ∈ s, Integrable (fun ω => Real.exp (a * |X i ω|)) μ)
    (hB : ∀ i ∈ s, (∫ ω, Real.exp (a * |X i ω|) ∂μ) ≤ B)
    {t : ℝ} (ht : |t| ≤ a / 2) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ s, centered (X i) μ) ω)) μ ∧
    mgf (∑ i ∈ s, centered (X i) μ) μ t ≤ Real.exp ((s.card : ℝ) * constant a B * t ^ 2) := by
  have hZm : ∀ i, Measurable (centered (X i) μ) := fun i => (hXm i).sub_const _
  have hZi := centered_independent hX
  have hMi (i : ι) (hi : i ∈ s) :=
    centered_mgf_bound (hXm i).aemeasurable ha hB₁ (he i hi) (hB i hi) ht
  refine ⟨hZi.integrable_exp_mul_sum hZm (fun i hi => (hMi i hi).1), ?_⟩
  rw [hZi.mgf_sum hZm s]
  calc
    _ ≤ ∏ i ∈ s, Real.exp (constant a B * t ^ 2) :=
      Finset.prod_le_prod (fun _ _ => mgf_nonneg) (fun i hi =>
        centered_mgf_le_exp (hXm i).aemeasurable ha hB₁ (he i hi) (hB i hi) ht)
    _ = _ := by
      rw [← Real.exp_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem sum_upper_tail {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {a B : ℝ} (ha : 0 < a) (hB₁ : 1 ≤ B) (s : Finset ι)
    (he : ∀ i ∈ s, Integrable (fun ω => Real.exp (a * |X i ω|)) μ)
    (hB : ∀ i ∈ s, (∫ ω, Real.exp (a * |X i ω|) ∂μ) ≤ B)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht : |t| ≤ a / 2) (ε : ℝ) :
    μ.real {ω | (s.card : ℝ) * ε ≤ (∑ i ∈ s, centered (X i) μ) ω} ≤
      Real.exp (-(s.card : ℝ) * (t * ε - constant a B * t ^ 2)) := by
  obtain ⟨hi, hb⟩ := sum_mgf_bound hXm hX ha hB₁ s he hB ht
  calc
    _ ≤ Real.exp (-t * ((s.card : ℝ) * ε)) * mgf (∑ i ∈ s, centered (X i) μ) μ t :=
      measure_ge_le_exp_mul_mgf _ ht₀ hi
    _ ≤ Real.exp (-t * ((s.card : ℝ) * ε)) *
        Real.exp ((s.card : ℝ) * constant a B * t ^ 2) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

end HotSpots.ExponentialMoment
