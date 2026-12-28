import HotSpots.Core.Statistics.GaussianStatisticMoments

/-! Apply the proved uniform concentration estimate to independent Gaussian statistics. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace HotSpots.GaussianStatistics

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem statistic_moments_of_law {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) (j : Fin 3)
    {X : Ω → ℝ} (hXm : Measurable X) (hX : μ.map X = gaussianReal 0 v) :
    Integrable (fun ω => Real.exp ((1 / 4 : ℝ) * |statistic ψ j (X ω)|)) μ ∧
      (∫ ω, Real.exp ((1 / 4 : ℝ) * |statistic ψ j (X ω)|) ∂μ) ≤ commonBound M := by
  obtain ⟨hi, hb⟩ := statistic_moments hψ hM hv hv₁ j
  have himap : Integrable (fun x : ℝ => Real.exp ((1 / 4 : ℝ) * |statistic ψ j x|)) (μ.map X) := by
    rwa [hX]
  refine ⟨himap.comp_aemeasurable hXm.aemeasurable, ?_⟩
  have he := integral_map hXm.aemeasurable himap.aestronglyMeasurable
  rw [hX] at he
  rw [← he]
  exact hb

omit [IsProbabilityMeasure μ] in
theorem statistic_mean_of_law {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) (j : Fin 3)
    {X : Ω → ℝ} (hXm : Measurable X) (hX : μ.map X = gaussianReal 0 v) :
    (∫ ω, statistic ψ j (X ω) ∂μ) = ∫ x : ℝ, statistic ψ j x ∂gaussianReal 0 v := by
  have hi := ExponentialMoment.integrable_of_exp_abs (statistic_measurable hψ j).aemeasurable
    (by norm_num : (0 : ℝ) < 1 / 4) (statistic_moments hψ hM hv hv₁ j).1
  have himap : Integrable (statistic ψ j) (μ.map X) := by rwa [hX]
  have he := integral_map hXm.aemeasurable himap.aestronglyMeasurable
  rw [hX] at he
  exact he.symm

def concentrationRate (M ε : ℝ) : ℝ := ExponentialMoment.rate (1 / 4) (commonBound M) ε

theorem concentrationRate_pos (M : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < concentrationRate M ε :=
  ExponentialMoment.rate_pos (by norm_num) (commonBound_ge_one M) hε

theorem empirical_statistic_deviation {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) {n : ℕ} (hn : 0 < n) {v : Fin n → ℝ≥0}
    (hv : ∀ i, (1 / 2 : ℝ≥0) ≤ v i) (hv₁ : ∀ i, v i ≤ 1)
    {X : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hX : ∀ i, μ.map (X i) = gaussianReal 0 (v i)) {ε : ℝ} (hε : 0 < ε) (j : Fin 3) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
      (statistic ψ j (X i ω) - ∫ x : ℝ, statistic ψ j x ∂gaussianReal 0 (v i))|} ≤
      2 * Real.exp (-concentrationRate M ε * n) := by
  have hvi (i : Fin n) : 0 < v i := lt_of_lt_of_le (by norm_num) (hv i)
  have hYi : iIndepFun (fun i ω => statistic ψ j (X i ω)) μ :=
    hind.comp (fun _ => statistic ψ j) (fun _ => statistic_measurable hψ j)
  have hYm (i : Fin n) : Measurable (fun ω => statistic ψ j (X i ω)) :=
    (statistic_measurable hψ j).comp (hXm i)
  have hmom (i : Fin n) := statistic_moments_of_law hψ hM (hvi i) (hv₁ i) j (hXm i) (hX i)
  have h := ExponentialMoment.empirical_deviation hn hYm hYi
    (by norm_num : (0 : ℝ) < 1 / 4) (commonBound_ge_one M) hε
    (fun i => (hmom i).1) (fun i => (hmom i).2)
  have hmean (i : Fin n) := statistic_mean_of_law hψ hM (hvi i) (hv₁ i) j (hXm i) (hX i)
  simp_rw [hmean] at h
  exact h

end HotSpots.GaussianStatistics
