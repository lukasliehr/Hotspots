import HotSpots.Core.Statistics.IndependentCenteredMoments

/-! Uniform two-sided exponential concentration of centered independent empirical averages. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace HotSpots.ExponentialMoment

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem sum_lower_tail {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {a B : ℝ} (ha : 0 < a) (hB₁ : 1 ≤ B) (s : Finset ι)
    (he : ∀ i ∈ s, Integrable (fun ω => Real.exp (a * |X i ω|)) μ)
    (hB : ∀ i ∈ s, (∫ ω, Real.exp (a * |X i ω|) ∂μ) ≤ B)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht : |t| ≤ a / 2) (ε : ℝ) :
    μ.real {ω | (∑ i ∈ s, centered (X i) μ) ω ≤ -(s.card : ℝ) * ε} ≤
      Real.exp (-(s.card : ℝ) * (t * ε - constant a B * t ^ 2)) := by
  have ht' : |-t| ≤ a / 2 := by simpa only [abs_neg] using ht
  obtain ⟨hi, hb⟩ := sum_mgf_bound hXm hX ha hB₁ s he hB ht'
  calc
    _ ≤ Real.exp (-(-t) * (-(s.card : ℝ) * ε)) * mgf (∑ i ∈ s, centered (X i) μ) μ (-t) :=
      measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr ht₀) hi
    _ ≤ Real.exp (-(-t) * (-(s.card : ℝ) * ε)) *
        Real.exp ((s.card : ℝ) * constant a B * (-t) ^ 2) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem sum_abs_tail {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {a B : ℝ} (ha : 0 < a) (hB₁ : 1 ≤ B) (s : Finset ι)
    (he : ∀ i ∈ s, Integrable (fun ω => Real.exp (a * |X i ω|)) μ)
    (hB : ∀ i ∈ s, (∫ ω, Real.exp (a * |X i ω|) ∂μ) ≤ B)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht : |t| ≤ a / 2) (ε : ℝ) :
    μ.real {ω | (s.card : ℝ) * ε ≤ |(∑ i ∈ s, centered (X i) μ) ω|} ≤
      2 * Real.exp (-(s.card : ℝ) * (t * ε - constant a B * t ^ 2)) := by
  have hsub : {ω | (s.card : ℝ) * ε ≤ |(∑ i ∈ s, centered (X i) μ) ω|} ⊆
      {ω | (∑ i ∈ s, centered (X i) μ) ω ≤ -(s.card : ℝ) * ε} ∪
      {ω | (s.card : ℝ) * ε ≤ (∑ i ∈ s, centered (X i) μ) ω} := by
    intro ω hω
    by_cases hz : 0 ≤ (∑ i ∈ s, centered (X i) μ) ω
    · exact Or.inr (by simpa only [mem_ofPred_eq, abs_of_nonneg hz] using hω)
    · left
      have h : (s.card : ℝ) * ε ≤ -(∑ i ∈ s, centered (X i) μ) ω := by
        simpa only [mem_ofPred_eq, abs_of_neg (lt_of_not_ge hz)] using hω
      change (∑ i ∈ s, centered (X i) μ) ω ≤ -(s.card : ℝ) * ε
      linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h := add_le_add (sum_lower_tail hXm hX ha hB₁ s he hB ht₀ ht ε)
    (sum_upper_tail hXm hX ha hB₁ s he hB ht₀ ht ε)
  simpa only [two_mul] using h

def tilt (a B ε : ℝ) : ℝ := min (a / 2) (ε / (2 * constant a B))
def rate (a B ε : ℝ) : ℝ := tilt a B ε * ε / 2

theorem tilt_conditions {a B ε : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hε : 0 < ε) :
    0 < tilt a B ε ∧ |tilt a B ε| ≤ a / 2 ∧
      rate a B ε ≤ tilt a B ε * ε - constant a B * (tilt a B ε) ^ 2 := by
  have hK := constant_pos ha hB
  have ht : 0 < tilt a B ε := lt_min (half_pos ha) (div_pos hε (by positivity))
  refine ⟨ht, ?_, ?_⟩
  · rw [abs_of_pos ht]
    exact min_le_left _ _
  · have hle : tilt a B ε ≤ ε / (2 * constant a B) := min_le_right _ _
    have hle' := (le_div_iff₀ (by positivity : 0 < 2 * constant a B)).mp hle
    have hmul := mul_le_mul_of_nonneg_right hle' ht.le
    unfold rate
    nlinarith

theorem rate_pos {a B ε : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hε : 0 < ε) : 0 < rate a B ε :=
  div_pos (mul_pos (tilt_conditions ha hB hε).1 hε) (by norm_num)

theorem finite_sum_deviation {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {a B ε : ℝ} (ha : 0 < a) (hB₁ : 1 ≤ B) (hε : 0 < ε) (s : Finset ι)
    (he : ∀ i ∈ s, Integrable (fun ω => Real.exp (a * |X i ω|)) μ)
    (hB : ∀ i ∈ s, (∫ ω, Real.exp (a * |X i ω|) ∂μ) ≤ B) :
    μ.real {ω | (s.card : ℝ) * ε ≤ |(∑ i ∈ s, centered (X i) μ) ω|} ≤
      2 * Real.exp (-rate a B ε * s.card) := by
  obtain ⟨ht₀, ht, hrate⟩ := tilt_conditions ha hB₁ hε
  refine (sum_abs_tail hXm hX ha hB₁ s he hB ht₀.le ht ε).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg s.card)
  nlinarith

theorem empirical_deviation {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) {a B ε : ℝ}
    (ha : 0 < a) (hB₁ : 1 ≤ B) (hε : 0 < ε)
    (he : ∀ i, Integrable (fun ω => Real.exp (a * |X i ω|)) μ)
    (hB : ∀ i, (∫ ω, Real.exp (a * |X i ω|) ∂μ) ≤ B) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - ∫ z, X i z ∂μ)|} ≤
      2 * Real.exp (-rate a B ε * n) := by
  have h := finite_sum_deviation hXm hX ha hB₁ hε Finset.univ (fun i _ => he i) (fun i _ => hB i)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hevent : {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - ∫ z, X i z ∂μ)|} =
      {ω | (n : ℝ) * ε ≤ |∑ i : Fin n, centered (X i) μ ω|} := by
    ext ω
    simp only [mem_ofPred_eq, centered, ← div_eq_inv_mul, abs_div, abs_of_pos hnR]
    rw [le_div_iff₀ hnR, mul_comm ε]
  rw [hevent]
  simpa only [Finset.card_univ, Fintype.card_fin, Finset.sum_apply] using h

end HotSpots.ExponentialMoment
