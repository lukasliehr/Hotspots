import HotSpots.Spectrum.GroundState.SeparatedVariance
import HotSpots.Spectrum.GroundState.LocalLogEnergy

/-! Uniform logarithmic variance excludes coexistence of zero and positive mass. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.LogEnergy

theorem exists_large_square (C : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ C < L ^ 2 := by
  refine ⟨|C| + 1, by positivity, ?_⟩
  nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg |C|]

theorem log_exp_parameter {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    Real.log (δ * Real.exp (-L)) + L = Real.log δ := by
  rw [Real.log_mul hδ.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

theorem positive_level_pos {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hp : μ {x | 0 < f x} ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ μ {x | δ ≤ f x} ≠ 0 := by
  have he : {x | 0 < f x} = ⋃ n : ℕ, {x | 1 / (n + 1 : ℝ) ≤ f x} := by
    ext x
    constructor
    · intro hx
      change 0 < f x at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact mem_iUnion.mpr ⟨n, hn.le⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact lt_of_lt_of_le (by positivity : 0 < 1 / (n + 1 : ℝ)) hn
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null (μ := μ) (he ▸ hp)
  exact ⟨1 / (n + 1 : ℝ), by positivity, hn.ne'⟩

theorem log_variance_cannot_mix {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEMeasurable f μ) (hA : μ {x | f x = 0} ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hB : μ {x | δ ≤ f x} ≠ 0)
    (hlog : ∀ ε : ℝ, 0 < ε → MemLp (fun x => Real.log (f x + ε)) 2 μ)
    (C : ℝ) (hbound : ∀ ε : ℝ, 0 < ε →
      (∫ x, (Real.log (f x + ε) - FiniteMean.mean μ (fun y => Real.log (f y + ε))) ^ 2 ∂μ) ≤ C) :
    False := by
  have hAr : 0 < μ.real {x | f x = 0} := ENNReal.toReal_pos hA (measure_ne_top _ _)
  have hBr : 0 < μ.real {x | δ ≤ f x} := ENNReal.toReal_pos hB (measure_ne_top _ _)
  have hm : μ.real univ ≠ 0 :=
    (ENNReal.toReal_pos (ne_of_gt ((bot_lt_iff_ne_bot.mpr hA).trans_le
      (measure_mono (subset_univ _)))) (measure_ne_top _ _)).ne'
  have hAn : NullMeasurableSet {x | f x = 0} μ := hf.nullMeasurableSet_preimage (measurableSet_singleton 0)
  have hBn : NullMeasurableSet {x | δ ≤ f x} μ := hf.nullMeasurableSet_preimage measurableSet_Ici
  have hprod := mul_pos hAr hBr
  obtain ⟨L, hL, hlarge⟩ := exists_large_square
    ((2 * μ.real univ * C) / (μ.real {x | f x = 0} * μ.real {x | δ ≤ f x}))
  let ε : ℝ := δ * Real.exp (-L)
  have hε : 0 < ε := mul_pos hδ (Real.exp_pos _)
  have ha : ∀ x ∈ {x | f x = 0}, Real.log (f x + ε) = Real.log ε := by
    intro x hx
    rw [hx, zero_add]
  have hb : ∀ y ∈ {x | δ ≤ f x}, Real.log ε + L ≤ Real.log (f y + ε) := by
    intro y hy
    change δ ≤ f y at hy
    rw [show Real.log ε + L = Real.log δ from log_exp_parameter hδ L]
    exact Real.log_le_log hδ (by linarith)
  have h := (FiniteMean.separated_sets_variance μ (hlog ε hε) hm hAn hBn hL ha hb).trans
    (mul_le_mul_of_nonneg_left (hbound ε hε) (by positivity : 0 ≤ 2 * μ.real univ))
  have hsmall : L ^ 2 ≤ (2 * μ.real univ * C) /
      (μ.real {x | f x = 0} * μ.real {x | δ ≤ f x}) := by
    apply (le_div_iff₀ hprod).mpr
    nlinarith only [h]
  exact (not_lt_of_ge hsmall) hlarge

theorem zero_or_positive_of_log_variance {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hlog : ∀ ε : ℝ, 0 < ε → MemLp (fun x => Real.log (f x + ε)) 2 μ)
    (C : ℝ) (hbound : ∀ ε : ℝ, 0 < ε →
      (∫ x, (Real.log (f x + ε) - FiniteMean.mean μ (fun y => Real.log (f y + ε))) ^ 2 ∂μ) ≤ C) :
    (∀ᵐ x ∂μ, f x = 0) ∨ (∀ᵐ x ∂μ, 0 < f x) := by
  by_cases hA : μ {x | f x = 0} = 0
  · right
    have hne : ∀ᵐ x ∂μ, f x ≠ 0 := by simpa only [ae_iff, not_not] using hA
    filter_upwards [hp, hne] with x hx hnx
    exact lt_of_le_of_ne hx (Ne.symm hnx)
  · by_cases hP : μ {x | 0 < f x} = 0
    · left
      have hnp : ∀ᵐ x ∂μ, ¬ 0 < f x := by simpa only [ae_iff, not_not] using hP
      filter_upwards [hp, hnp] with x hx hnx
      exact le_antisymm (not_lt.mp hnx) hx
    · obtain ⟨δ, hδ, hB⟩ := positive_level_pos μ f hP
      exact (log_variance_cannot_mix μ hf hA hδ hB hlog C hbound).elim

end HotSpots.LogEnergy
