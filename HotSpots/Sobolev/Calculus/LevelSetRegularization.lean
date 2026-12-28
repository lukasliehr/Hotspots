import Mathlib

/-! Smooth uniformly small scalar functions whose derivatives converge
to the indicator of one level. Arctangent avoids any support assumptions. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.LevelSet

def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_le_one (n : ℕ) : scale n ≤ 1 := by
  unfold scale
  apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def regularize (c δ x : ℝ) : ℝ := δ * Real.arctan ((x - c) / δ)

def coefficient (c δ x : ℝ) : ℝ := δ ^ 2 / ((x - c) ^ 2 + δ ^ 2)

theorem regularize_smooth (c δ : ℝ) : ContDiff ℝ 1 (regularize c δ) := by
  unfold regularize
  exact contDiff_const.mul (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).div_const δ))

theorem regularize_hasDerivAt (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (regularize c δ) (coefficient c δ x) x := by
  have h : HasDerivAt (regularize c δ) (δ * ((1 + ((x - c) / δ) ^ 2)⁻¹ * (1 / δ))) x := by
    convert ((((hasDerivAt_id x).sub_const c).div_const δ).arctan).const_mul δ using 1 <;>
      first | rfl | simp only [id_eq, one_div]
  have he : δ * ((1 + ((x - c) / δ) ^ 2)⁻¹ * (1 / δ)) = coefficient c δ x := by
    unfold coefficient
    have hd : δ ≠ 0 := hδ.ne'
    have hd2 : (x - c) ^ 2 + δ ^ 2 ≠ 0 := by positivity
    have hden : 1 + ((x - c) / δ) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [he] at h
  exact h

theorem regularize_deriv (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (regularize c δ) x = coefficient c δ x := (regularize_hasDerivAt c hδ x).deriv

theorem coefficient_bounds (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ coefficient c δ x ∧ coefficient c δ x ≤ 1 := by
  unfold coefficient
  constructor
  · positivity
  · apply (div_le_one (by positivity : 0 < (x - c) ^ 2 + δ ^ 2)).mpr
    nlinarith [sq_nonneg (x - c)]

theorem regularize_deriv_norm_le (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ‖deriv (regularize c δ) x‖ ≤ 1 := by
  rw [regularize_deriv c hδ, Real.norm_eq_abs, abs_of_nonneg (coefficient_bounds c hδ x).1]
  exact (coefficient_bounds c hδ x).2

theorem regularize_norm_le (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ‖regularize c δ x‖ ≤ δ * (Real.pi / 2) := by
  have ha : |Real.arctan ((x - c) / δ)| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  unfold regularize
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos hδ, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ha hδ.le

theorem regularize_tendsto (c x : ℝ) :
    Tendsto (fun n => regularize c (scale n) x) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun n => regularize_norm_le c (scale_pos n) x)
  simpa only [zero_mul] using scale_tendsto.mul_const (Real.pi / 2)

theorem coefficient_tendsto (c x : ℝ) :
    Tendsto (fun n => coefficient c (scale n) x) atTop (𝓝 (if x = c then 1 else 0)) := by
  by_cases hx : x = c
  · subst x
    have he (n : ℕ) : coefficient c (scale n) c = 1 := by
      unfold coefficient
      simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
      exact div_self (pow_pos (scale_pos n) 2).ne'
    simpa only [he, ite_true] using (tendsto_const_nhds (x := (1 : ℝ)))
  · have hden : (x - c) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx)
    have ht := (scale_tendsto.pow 2).div
      ((tendsto_const_nhds (x := (x - c) ^ 2)).add (scale_tendsto.pow 2))
      (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hden)
    change Tendsto (fun n => coefficient c (scale n) x) atTop
      (𝓝 ((0 : ℝ) ^ 2 / ((x - c) ^ 2 + 0 ^ 2))) at ht
    simpa only [coefficient, Pi.div_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, zero_div, if_neg hx] using ht

end HotSpots.LevelSet
