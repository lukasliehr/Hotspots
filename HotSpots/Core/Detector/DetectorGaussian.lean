import HotSpots.Core.Detector.DetectorIntegral

/-! An explicit uniform negative expectation for the actual reflected smooth bump. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HotSpots.Detector

def gaussianMargin (a : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 + 3 * a / 4) ^ 2) * (a / 2)

theorem gaussianMargin_pos {a : ℝ} (ha : 0 < a) : 0 < gaussianMargin a := by
  unfold gaussianMargin
  positivity

theorem gaussian_reflection (v : ℝ≥0) (u : ℝ) :
    gaussianPDFReal 0 v (1 - u) =
      gaussianPDFReal 0 v (1 + u) * Real.exp (2 * u / v) := by
  unfold gaussianPDFReal
  simp only [sub_zero]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem gaussian_outer_lower {a : ℝ} (ha : 0 < a) {v : ℝ≥0}
    (hv₀ : (1 / 2 : ℝ≥0) ≤ v) (hv₁ : v ≤ 1) {u : ℝ}
    (hu : u ∈ Icc (a / 4) (3 * a / 4)) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 + 3 * a / 4) ^ 2) ≤
      gaussianPDFReal 0 v (1 + u) := by
  have hvR₀ : (1 / 2 : ℝ) ≤ v := by exact_mod_cast hv₀
  have hvR₁ : (v : ℝ) ≤ 1 := by exact_mod_cast hv₁
  have hvR : 0 < (v : ℝ) := by linarith
  have hu₀ : 0 ≤ u := by linarith [hu.1]
  have hnorm : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    apply inv_anti₀ (by positivity : 0 < Real.sqrt (2 * Real.pi * v))
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_pos]
  have hsq : (1 + u) ^ 2 ≤ (1 + 3 * a / 4) ^ 2 := by
    nlinarith [hu.2]
  have hexp : -(1 + 3 * a / 4) ^ 2 ≤ -(1 + u) ^ 2 / (2 * (v : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * (v : ℝ))).mpr
    nlinarith [sq_nonneg (1 + 3 * a / 4)]
  unfold gaussianPDFReal
  simp only [sub_zero]
  exact mul_le_mul hnorm (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)

theorem gaussian_gap_lower {a : ℝ} (ha : 0 < a) {v : ℝ≥0}
    (hv₀ : (1 / 2 : ℝ≥0) ≤ v) (hv₁ : v ≤ 1) {u : ℝ}
    (hu : u ∈ Icc (a / 4) (3 * a / 4)) :
    gaussianMargin a ≤ gaussianPDFReal 0 v (1 - u) - gaussianPDFReal 0 v (1 + u) := by
  have hvR₀ : (1 / 2 : ℝ) ≤ v := by exact_mod_cast hv₀
  have hvR₁ : (v : ℝ) ≤ 1 := by exact_mod_cast hv₁
  have hvR : 0 < (v : ℝ) := by linarith
  have hquot : a / 2 ≤ 2 * u / (v : ℝ) := by
    apply (le_div_iff₀ hvR).mpr
    nlinarith [hu.1]
  have hfactor : a / 2 ≤ Real.exp (2 * u / (v : ℝ)) - 1 := by
    linarith [Real.add_one_le_exp (2 * u / (v : ℝ))]
  have h := mul_le_mul (gaussian_outer_lower ha hv₀ hv₁ hu) hfactor
    (by positivity : 0 ≤ a / 2) (gaussianPDFReal_nonneg 0 v (1 + u))
  rw [gaussian_reflection]
  unfold gaussianMargin
  nlinarith

theorem gaussian_expectation_negative {a : ℝ} (ha : 0 < a) {v : ℝ≥0}
    (hv₀ : (1 / 2 : ℝ≥0) ≤ v) (hv₁ : v ≤ 1) :
    (∫ r, antisymmetric (omega a ha) r ∂gaussianReal 0 v) ≤ -gaussianMargin a := by
  have hv : v ≠ 0 := by
    have : (0 : ℝ≥0) < v := lt_of_lt_of_le (by norm_num) hv₀
    exact this.ne'
  have hp : Continuous (gaussianPDFReal 0 v) := by
    unfold gaussianPDFReal
    fun_prop
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have he : (∫ r, gaussianPDFReal 0 v r * antisymmetric (omega a ha) r) =
      ∫ u, omega a ha u * (gaussianPDFReal 0 v (1 + u) - gaussianPDFReal 0 v (1 - u)) := by
    simp_rw [mul_comm (gaussianPDFReal 0 v _)]
    exact reflected_integral (omega_contDiff a ha).continuous (omega_compactSupport a ha) hp
  rw [he]
  calc
    _ ≤ ∫ u, omega a ha u * (-gaussianMargin a) := by
      apply integral_mono
      · exact weighted_integrable (omega_contDiff a ha).continuous
          (omega_compactSupport a ha) (by fun_prop)
      · exact (omega_integrable a ha).mul_const _
      · intro u
        by_cases hz : omega a ha u = 0
        · simp [hz]
        · have hu := omega_tsupport a ha (subset_tsupport _ hz)
          apply mul_le_mul_of_nonneg_left _ (omega_nonneg a ha u)
          linarith [gaussian_gap_lower ha hv₀ hv₁ hu]
    _ = -gaussianMargin a := by rw [integral_mul_const, omega_integral, one_mul]

end HotSpots.Detector
