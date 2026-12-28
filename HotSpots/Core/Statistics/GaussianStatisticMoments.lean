import HotSpots.Core.Statistics.GaussianSquareExponential
import HotSpots.Core.Statistics.ExcessRegularity

/-! A common exponential absolute-moment bound for all three actual Gaussian statistics. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HotSpots.GaussianStatistics

theorem excess_exponential_integrable {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) :
    Integrable (fun x : ℝ => Real.exp (Clipping.excess x / 4)) (gaussianReal 0 v) := by
  apply (square_exponential_integrable hv hv₁).mono' (by
    have h := Clipping.excess_contDiff.continuous.measurable
    fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Clipping.excess_le_sq x) (by norm_num))

theorem excess_exponential_bound {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) :
    (∫ x : ℝ, Real.exp (Clipping.excess x / 4) ∂gaussianReal 0 v) ≤ Real.sqrt 2 := by
  refine (integral_mono (excess_exponential_integrable hv hv₁) (square_exponential_integrable hv hv₁) ?_).trans
    (square_exponential_bound hv hv₁)
  intro x
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Clipping.excess_le_sq x) (by norm_num))

theorem bounded_exponential_integrable {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) (v : ℝ≥0) :
    Integrable (fun x : ℝ => Real.exp (|ψ x| / 4)) (gaussianReal 0 v) := by
  apply (integrable_const (Real.exp (M / 4))).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hM x) (by norm_num))

theorem bounded_exponential_bound {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) (v : ℝ≥0) :
    (∫ x : ℝ, Real.exp (|ψ x| / 4) ∂gaussianReal 0 v) ≤ Real.exp (M / 4) := by
  have h := integral_mono (bounded_exponential_integrable hψ hM v) (integrable_const (Real.exp (M / 4)))
    (fun x => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hM x) (by norm_num)))
  simpa using h

def commonBound (M : ℝ) : ℝ := max (Real.sqrt 2) (Real.exp (M / 4))

theorem commonBound_ge_one (M : ℝ) : 1 ≤ commonBound M := by
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact hs.trans (le_max_left _ _)

def statistic (ψ : ℝ → ℝ) : Fin 3 → ℝ → ℝ := ![fun x : ℝ => x ^ 2, Clipping.excess, ψ]

theorem statistic_measurable {ψ : ℝ → ℝ} (hψ : Measurable ψ) (j : Fin 3) :
    Measurable (statistic ψ j) := by
  fin_cases j
  · exact measurable_id.pow_const 2
  · exact Clipping.excess_contDiff.continuous.measurable
  · exact hψ

theorem statistic_moments {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) (j : Fin 3) :
    Integrable (fun x : ℝ => Real.exp ((1 / 4 : ℝ) * |statistic ψ j x|)) (gaussianReal 0 v) ∧
    (∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * |statistic ψ j x|) ∂gaussianReal 0 v) ≤ commonBound M := by
  let P : (ℝ → ℝ) → Prop := fun g => Integrable g (gaussianReal 0 v) ∧
    (∫ x, g x ∂gaussianReal 0 v) ≤ commonBound M
  change P (fun x => Real.exp ((1 / 4 : ℝ) * |statistic ψ j x|))
  fin_cases j
  · change P (fun x => Real.exp ((1 / 4 : ℝ) * |statistic ψ 0 x|))
    have he : (fun x => Real.exp ((1 / 4 : ℝ) * |statistic ψ 0 x|)) = fun x : ℝ => Real.exp (x ^ 2 / 4) := by
      funext x
      simp only [statistic, Matrix.cons_val_zero, abs_of_nonneg (sq_nonneg x)]
      congr 1
      ring
    rw [he]
    exact ⟨square_exponential_integrable hv hv₁, (square_exponential_bound hv hv₁).trans (le_max_left _ _)⟩
  · change P (fun x => Real.exp ((1 / 4 : ℝ) * |statistic ψ 1 x|))
    have he : (fun x => Real.exp ((1 / 4 : ℝ) * |statistic ψ 1 x|)) =
        fun x : ℝ => Real.exp (Clipping.excess x / 4) := by
      funext x
      change Real.exp ((1 / 4 : ℝ) * |Clipping.excess x|) = _
      rw [abs_of_nonneg (Clipping.excess_nonneg x)]
      congr 1
      ring
    rw [he]
    exact ⟨excess_exponential_integrable hv hv₁, (excess_exponential_bound hv hv₁).trans (le_max_left _ _)⟩
  · change P (fun x => Real.exp ((1 / 4 : ℝ) * |statistic ψ 2 x|))
    have he : (fun x => Real.exp ((1 / 4 : ℝ) * |statistic ψ 2 x|)) =
        fun x : ℝ => Real.exp (|ψ x| / 4) := by
      funext x
      change Real.exp ((1 / 4 : ℝ) * |ψ x|) = _
      congr 1
      ring
    rw [he]
    exact ⟨bounded_exponential_integrable hψ hM v, (bounded_exponential_bound hψ hM v).trans (le_max_right _ _)⟩

theorem excess_integrable {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) :
    Integrable Clipping.excess (gaussianReal 0 v) := by
  apply ExponentialMoment.integrable_of_exp_abs Clipping.excess_contDiff.continuous.measurable.aemeasurable
    (by norm_num : (0 : ℝ) < 1 / 4)
  have he : (fun x => Real.exp ((1 / 4 : ℝ) * |Clipping.excess x|)) =
      fun x : ℝ => Real.exp (Clipping.excess x / 4) := by
    funext x
    rw [abs_of_nonneg (Clipping.excess_nonneg x)]
    congr 1
    ring
  rw [he]
  exact excess_exponential_integrable hv hv₁

end HotSpots.GaussianStatistics
