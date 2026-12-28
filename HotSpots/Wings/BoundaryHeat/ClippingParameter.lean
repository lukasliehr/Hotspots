import HotSpots.Core.Statistics.VectorClipping

/-! Clipping depends Lipschitz continuously on its scalar parameter. -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace HotSpots.Clipping

theorem scalar_parameter_bound (a b r : ℝ) :
    |scalar a r - scalar b r| ≤ |a - b| * |r| := by
  by_cases hl : r ≤ -1
  · rw [scalar_left a hl, scalar_left b hl,
      show a * r + a - 1 - (b * r + b - 1) = (a - b) * (r + 1) by ring, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_of_nonpos (by linarith : r + 1 ≤ 0), abs_of_nonpos (by linarith : r ≤ 0)]
    linarith
  · by_cases hr : 1 ≤ r
    · rw [scalar_right a hr, scalar_right b hr,
        show a * r + 1 - a - (b * r + 1 - b) = (a - b) * (r - 1) by ring, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_nonneg (by linarith : 0 ≤ r - 1), abs_of_nonneg (by linarith : 0 ≤ r)]
      linarith
    · have hmid : r ∈ Icc (-1 : ℝ) 1 := ⟨(lt_of_not_ge hl).le, (lt_of_not_ge hr).le⟩
      rw [scalar_middle a hmid, scalar_middle b hmid, sub_self, abs_zero]
      positivity

theorem vector_parameter_bound {n : ℕ} (a b : ℝ) (y : Space n) :
    ‖vector a y - vector b y‖ ≤ |a - b| * ‖y‖ := by
  have h : ‖vector a y - vector b y‖ ≤ ‖(a - b) • y‖ := by
    apply norm_le_of_abs_apply_le
    intro i
    change |scalar a (y i) - scalar b (y i)| ≤ |(a - b) * y i|
    rw [abs_mul]
    exact scalar_parameter_bound a b (y i)
  simpa only [norm_smul, Real.norm_eq_abs] using h

theorem vector_parameter_lipschitz {n : ℕ} (y : Space n) :
    LipschitzWith ‖y‖₊ (fun a : ℝ => vector a y) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa only [dist_eq_norm, Real.norm_eq_abs, coe_nnnorm, mul_comm] using vector_parameter_bound a b y

end HotSpots.Clipping
