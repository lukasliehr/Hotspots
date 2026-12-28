import HotSpots.Core.Statistics.CenteredConcentration
import HotSpots.Core.Statistics.VectorClipping

/-! Exact exponential square moments of centered Gaussians in the prescribed variance range. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HotSpots.GaussianStatistics

theorem integrable_density_iff {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    Integrable f (gaussianReal 0 v) ↔ Integrable (fun x => gaussianPDFReal 0 v x * f x) volume := by
  rw [gaussianReal_of_var_ne_zero 0 hv]
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
    (Filter.Eventually.of_forall fun x => (show gaussianPDF 0 v x < ⊤ from gaussianPDF_lt_top))]
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v _), smul_eq_mul]

def quadraticCoefficient (v : ℝ≥0) : ℝ := 1 / (2 * (v : ℝ)) - 1 / 4

theorem coefficient_identity {v : ℝ≥0} (hv : 0 < v) :
    quadraticCoefficient v * (2 * (v : ℝ)) = 1 - (v : ℝ) / 2 := by
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  unfold quadraticCoefficient
  field_simp
  ring

theorem coefficient_pos {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) :
    0 < quadraticCoefficient v := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvR₁ : (v : ℝ) ≤ 1 := by exact_mod_cast hv₁
  have h := coefficient_identity hv
  have hp : 0 < 1 - (v : ℝ) / 2 := by linarith
  exact pos_of_mul_pos_left (h.symm ▸ hp) (by positivity : 0 ≤ 2 * (v : ℝ))

theorem square_density (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v x * Real.exp (x ^ 2 / 4) =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-quadraticCoefficient v * x ^ 2) := by
  unfold gaussianPDFReal
  rw [sub_zero, mul_assoc, ← Real.exp_add]
  apply congrArg (fun r : ℝ => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp r)
  unfold quadraticCoefficient
  ring

theorem square_exponential_integrable {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) :
    Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 v) := by
  rw [integrable_density_iff hv.ne']
  simp_rw [square_density]
  exact (integrable_exp_neg_mul_sq (coefficient_pos hv hv₁)).const_mul _

theorem square_exponential_integral {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) :
    (∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂gaussianReal 0 v) = 1 / Real.sqrt (1 - (v : ℝ) / 2) := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvR₁ : (v : ℝ) ≤ 1 := by exact_mod_cast hv₁
  have hc := coefficient_pos hv hv₁
  have hu : 0 < 1 - (v : ℝ) / 2 := by linarith
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simp only [smul_eq_mul]
  simp_rw [square_density]
  rw [integral_const_mul, integral_gaussian]
  calc
    _ = Real.sqrt ((Real.pi / quadraticCoefficient v) / (2 * Real.pi * v)) := by
      rw [Real.sqrt_div (by positivity : 0 ≤ Real.pi / quadraticCoefficient v) (2 * Real.pi * v)]
      ring
    _ = Real.sqrt (1 / (quadraticCoefficient v * (2 * (v : ℝ)))) := by
      congr 1
      field_simp
    _ = Real.sqrt (1 / (1 - (v : ℝ) / 2)) := by rw [coefficient_identity hv]
    _ = _ := by rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]

theorem square_exponential_bound {v : ℝ≥0} (hv : 0 < v) (hv₁ : v ≤ 1) :
    (∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂gaussianReal 0 v) ≤ Real.sqrt 2 := by
  rw [square_exponential_integral hv hv₁]
  have he : 1 / Real.sqrt (1 - (v : ℝ) / 2) = Real.sqrt (1 / (1 - (v : ℝ) / 2)) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  rw [he]
  apply Real.sqrt_le_sqrt
  have hvR₁ : (v : ℝ) ≤ 1 := by exact_mod_cast hv₁
  apply (div_le_iff₀ (by linarith : 0 < 1 - (v : ℝ) / 2)).mpr
  linarith

end HotSpots.GaussianStatistics
