import HotSpots.Foundations.ScalarGaussianSecondDerivative

/-! Exact drift and noise coefficients of the boundary detector's scalar OU integral. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff
namespace HotSpots.ScalarOU

def decay (t : ℝ) : ℝ := Real.exp (-t / 4)
def noise (t : ℝ) : ℝ := 2 * Real.sqrt (1 - Real.exp (-t / 2))

theorem decay_pos (t : ℝ) : 0 < decay t := Real.exp_pos _
theorem decay_le_one {t : ℝ} (ht : 0 ≤ t) : decay t ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem decay_squared (t : ℝ) : decay t ^ 2 = Real.exp (-t / 2) := by
  rw [decay, ← Real.exp_nat_mul]
  congr 1
  ring

theorem decay_hasDerivAt (t : ℝ) : HasDerivAt decay (-decay t / 4) t := by
  have hh := (((hasDerivAt_id t).neg.div_const 4).exp)
  simp only [Pi.neg_apply, id_eq] at hh
  have he : Real.exp (-t / 4) * (-1 / 4) = -decay t / 4 := by dsimp [decay]; ring
  rw [he] at hh
  exact hh

theorem noise_nonneg (t : ℝ) : 0 ≤ noise t := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem noise_pos {t : ℝ} (ht : 0 < t) : 0 < noise t := by
  apply mul_pos (by norm_num)
  apply Real.sqrt_pos.mpr
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem noise_squared {t : ℝ} (ht : 0 ≤ t) : noise t ^ 2 = 4 * (1 - Real.exp (-t / 2)) := by
  have h : 0 ≤ 1 - Real.exp (-t / 2) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  rw [noise, mul_pow, Real.sq_sqrt h]
  norm_num

theorem noise_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt noise (decay t ^ 2 / noise t) t := by
  have h : 0 < 1 - Real.exp (-t / 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hh := ((((hasDerivAt_id t).neg.div_const 2).exp.const_sub 1).sqrt h.ne').const_mul 2
  simp only [Pi.neg_apply, id_eq] at hh
  have he : 2 * (-(Real.exp (-t / 2) * (-1 / 2)) /
      (2 * Real.sqrt (1 - Real.exp (-t / 2)))) = decay t ^ 2 / noise t := by
    rw [decay_squared]
    dsimp only [noise]
    ring
  rw [he] at hh
  exact hh

theorem decay_continuous : Continuous decay := by unfold decay; fun_prop
theorem noise_continuous : Continuous noise := by unfold noise; fun_prop

@[simp] theorem decay_zero : decay 0 = 1 := by simp [decay]
@[simp] theorem noise_zero : noise 0 = 0 := by simp [noise]

end HotSpots.ScalarOU
