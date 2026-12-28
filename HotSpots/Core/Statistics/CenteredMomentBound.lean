import HotSpots.Core.Statistics.ExponentialMomentCentering

/-! The centered MGF has a uniform quadratic bound on the prescribed interval. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace HotSpots.ExponentialMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem local_taylor_bound (a t z : ℝ) (ht : |t| ≤ a / 2) :
    Real.exp (t * z) ≤ 1 + t * z + t ^ 2 * (z ^ 2 * Real.exp (a / 2 * |z|)) := by
  calc
    _ ≤ 1 + t * z + (t * z) ^ 2 * Real.exp |t * z| := exp_taylor_bound _
    _ ≤ 1 + t * z + (t * z) ^ 2 * Real.exp (a / 2 * |z|) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg z)
    _ = _ := by ring

theorem centered_mgf_bound {X : Ω → ℝ} (hX : AEMeasurable X μ) {a B : ℝ}
    (ha : 0 < a) (hB₁ : 1 ≤ B)
    (he : Integrable (fun ω => Real.exp (a * |X ω|)) μ)
    (hB : (∫ ω, Real.exp (a * |X ω|) ∂μ) ≤ B) {t : ℝ} (ht : |t| ≤ a / 2) :
    Integrable (fun ω => Real.exp (t * centered X μ ω)) μ ∧
      mgf (centered X μ) μ t ≤ 1 + constant a B * t ^ 2 := by
  have hXi := integrable_of_exp_abs hX ha he
  have hZi := centered_integrable hXi
  have hZm : AEMeasurable (centered X μ) μ := hX.sub_const _
  obtain ⟨hRi, hRb⟩ := centered_remainder_integrable_and_bound hX ha hB₁ he hB
  have hU₁ : Integrable (fun ω => 1 + t * centered X μ ω) μ :=
    (integrable_const (1 : ℝ)).add (hZi.const_mul t)
  have hUi := hU₁.add (hRi.const_mul (t ^ 2))
  have hEi : Integrable (fun ω => Real.exp (t * centered X μ ω)) μ := by
    apply hUi.mono' (by fun_prop)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact local_taylor_bound a t (centered X μ ω) ht
  refine ⟨hEi, ?_⟩
  calc
    _ ≤ ∫ ω, 1 + t * centered X μ ω +
        t ^ 2 * (centered X μ ω ^ 2 * Real.exp (a / 2 * |centered X μ ω|)) ∂μ :=
      integral_mono hEi hUi (fun ω => local_taylor_bound a t (centered X μ ω) ht)
    _ = 1 + t ^ 2 * (∫ ω, centered X μ ω ^ 2 * Real.exp (a / 2 * |centered X μ ω|) ∂μ) := by
      rw [integral_add hU₁ (hRi.const_mul (t ^ 2)),
        integral_add (integrable_const _) (hZi.const_mul t)]
      simp only [integral_const_mul, centered_mean_zero hXi, mul_zero, add_zero]
      simp
    _ ≤ 1 + constant a B * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hRb (sq_nonneg t)]

theorem centered_cgf_bound {X : Ω → ℝ} (hX : AEMeasurable X μ) {a B : ℝ}
    (ha : 0 < a) (hB₁ : 1 ≤ B)
    (he : Integrable (fun ω => Real.exp (a * |X ω|)) μ)
    (hB : (∫ ω, Real.exp (a * |X ω|) ∂μ) ≤ B) {t : ℝ} (ht : |t| ≤ a / 2) :
    cgf (centered X μ) μ t ≤ constant a B * t ^ 2 := by
  obtain ⟨hi, hb⟩ := centered_mgf_bound hX ha hB₁ he hB ht
  have h := Real.log_le_sub_one_of_pos (mgf_pos hi)
  unfold cgf
  linarith

theorem centered_mgf_le_exp {X : Ω → ℝ} (hX : AEMeasurable X μ) {a B : ℝ}
    (ha : 0 < a) (hB₁ : 1 ≤ B)
    (he : Integrable (fun ω => Real.exp (a * |X ω|)) μ)
    (hB : (∫ ω, Real.exp (a * |X ω|) ∂μ) ≤ B) {t : ℝ} (ht : |t| ≤ a / 2) :
    mgf (centered X μ) μ t ≤ Real.exp (constant a B * t ^ 2) := by
  exact (centered_mgf_bound hX ha hB₁ he hB ht).2.trans
    (by simpa only [add_comm] using Real.add_one_le_exp (constant a B * t ^ 2))

end HotSpots.ExponentialMoment
