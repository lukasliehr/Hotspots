import HotSpots.Core.SpectralGap.CoreExceptionalEvents

/-! Concentration written in terms of actual empirical averages of Euclidean coordinates. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace HotSpots.CoreMass

theorem gaussian_square_mean (v : ℝ≥0) : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = v := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral aemeasurable_id] at h
  simpa only [id_eq, integral_id_gaussianReal, sub_zero] using h

theorem centered_average {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) (m : ℝ) (y : Space n) :
    (n : ℝ)⁻¹ * ∑ i, (g (y i) - m) = Empirical.average g y - m := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hnR, one_mul,
    Empirical.average]

theorem statistic_deviation {n : ℕ} (hn : 0 < n) {μ : Measure (Space n)}
    [IsProbabilityMeasure μ] {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) (hind : iIndepFun (fun i (y : Space n) => y i) μ)
    (hlaw : ∀ i : Fin n, μ.map (fun y : Space n => y i) = gaussianReal 0 (1 / 2))
    {ε : ℝ} (hε : 0 < ε) (j : Fin 3) :
    μ.real (deviationEvent (GaussianStatistics.statistic ψ j)
      (∫ x, GaussianStatistics.statistic ψ j x ∂gaussianReal 0 (1 / 2)) ε) ≤
      2 * Real.exp (-GaussianStatistics.concentrationRate M ε * n) := by
  have h := GaussianStatistics.empirical_statistic_deviation hψ hM hn
    (v := fun _ => (1 / 2 : ℝ≥0)) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun i => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).measurable) hind hlaw hε j
  change μ.real {y : Space n | ε ≤ |(n : ℝ)⁻¹ * ∑ i,
    (GaussianStatistics.statistic ψ j (y i) -
      ∫ x, GaussianStatistics.statistic ψ j x ∂gaussianReal 0 (1 / 2))|} ≤ _ at h
  simp_rw [centered_average hn] at h
  exact h

theorem exceptional_probability {n : ℕ} (hn : 0 < n) {μ : Measure (Space n)}
    [IsProbabilityMeasure μ] {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) (hind : iIndepFun (fun i (y : Space n) => y i) μ)
    (hlaw : ∀ i : Fin n, μ.map (fun y : Space n => y i) = gaussianReal 0 (1 / 2))
    {β : ℝ} (hβ : 0 < β)
    (hf : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β) (b : ℝ) :
    μ.real (exceptional ψ β GaussianStatistics.baselineExcess b) ≤
      6 * Real.exp (-GaussianStatistics.concentrationRate M
        (deviation β GaussianStatistics.baselineExcess) * n) := by
  have hd := GaussianStatistics.baselineExcess_pos
  have hε := deviation_pos hβ hd
  have h₀ := statistic_deviation hn hψ hM hind hlaw hε 0
  have h₁ := statistic_deviation hn hψ hM hind hlaw hε 1
  have h₂ := statistic_deviation hn hψ hM hind hlaw hε 2
  have hsq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (1 / 2)) = (1 / 2 : ℝ) := by
    simpa using gaussian_square_mean (1 / 2)
  change μ.real (deviationEvent (fun x : ℝ => x ^ 2)
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (1 / 2)) _) ≤ _ at h₀
  rw [hsq] at h₀
  change μ.real (deviationEvent Clipping.excess GaussianStatistics.baselineExcess _) ≤ _ at h₁
  change μ.real (deviationEvent ψ (∫ x, ψ x ∂gaussianReal 0 (1 / 2)) _) ≤ _ at h₂
  have hsub := measureReal_mono (μ := μ) (exceptional_subset ψ b hβ hd hf)
  refine hsub.trans ?_
  have hu := measureReal_union_le (μ := μ)
    (deviationEvent (n := n) (fun r : ℝ => r ^ 2) (1 / 2) (deviation β GaussianStatistics.baselineExcess) ∪
      deviationEvent ψ (∫ x, ψ x ∂gaussianReal 0 (1 / 2)) (deviation β GaussianStatistics.baselineExcess))
    (deviationEvent Clipping.excess GaussianStatistics.baselineExcess (deviation β GaussianStatistics.baselineExcess))
  have hv := measureReal_union_le (μ := μ)
    (deviationEvent (n := n) (fun r : ℝ => r ^ 2) (1 / 2) (deviation β GaussianStatistics.baselineExcess))
    (deviationEvent ψ (∫ x, ψ x ∂gaussianReal 0 (1 / 2)) (deviation β GaussianStatistics.baselineExcess))
  linarith

end HotSpots.CoreMass
