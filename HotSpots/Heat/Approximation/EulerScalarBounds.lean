import HotSpots.Heat.Approximation.EulerLogBounds

/-! Uniform compact-interval and decreasing-tail estimates. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.Spectral

theorem scalarEuler_antitone (n : ℕ) : AntitoneOn (scalarEuler n) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold scalarEuler
  apply pow_le_pow_left₀ (by positivity)
  apply inv_anti₀ (by positivity)
  exact add_le_add_right (div_le_div_of_nonneg_right hxy (by positivity : (0 : ℝ) ≤ n + 1)) 1

theorem scalarEuler_exp_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ scalarEuler n x := by
  rw [scalarEuler_exp n hx]
  exact Real.exp_le_exp.mpr (scalarEuler_log_error n hx).1

theorem scalarEuler_error_le_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |scalarEuler n x - Real.exp (-x)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (scalarEuler_exp_le n hx))]
  linarith [scalarEuler_le_one n hx, Real.exp_pos (-x)]

theorem scalarEuler_compact_bound (n : ℕ) {x R : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) :
    |scalarEuler n x - Real.exp (-x)| ≤ Real.exp (R ^ 2 / (2 * (n + 1))) - 1 := by
  have hp : (0 : ℝ) < 2 * (n + 1) := by positivity
  have he : scalarEuler n x ≤ Real.exp (-x) * Real.exp (R ^ 2 / (2 * (n + 1))) := by
    rw [scalarEuler_exp n hx, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact (scalarEuler_log_error n hx).2.trans (add_le_add_right
      (div_le_div_of_nonneg_right (by nlinarith : x ^ 2 ≤ R ^ 2) hp.le) (-x))
  have hz : 0 ≤ Real.exp (R ^ 2 / (2 * (n + 1))) - 1 := by
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hm := mul_le_mul_of_nonneg_right h1 hz
  rw [abs_of_nonneg (sub_nonneg.mpr (scalarEuler_exp_le n hx))]
  nlinarith

theorem scalarEuler_tail_bound (n : ℕ) {x R : ℝ} (hR : 0 ≤ R) (hRx : R ≤ x) :
    |scalarEuler n x - Real.exp (-x)| ≤ scalarEuler n R + Real.exp (-R) := by
  have hx := hR.trans hRx
  rw [abs_of_nonneg (sub_nonneg.mpr (scalarEuler_exp_le n hx))]
  have hm := scalarEuler_antitone n hR hx hRx
  linarith [Real.exp_pos (-x), Real.exp_pos (-R)]

theorem scalarEuler_tendsto (x : ℝ) :
    Tendsto (fun n => scalarEuler n x) atTop (𝓝 (Real.exp (-x))) := by
  simpa only [scalarEuler_eq_factor, heatFactor, NNReal.coe_one, mul_one] using
    eulerFactor_tendsto x 1

end HotSpots.Spectral
