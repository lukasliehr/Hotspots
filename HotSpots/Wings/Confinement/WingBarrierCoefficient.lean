import HotSpots.Wings.Confinement.GaussianAffineBarrier

/-! The exact positive residual coefficient of the wing's linear barrier. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Wing

theorem barrier_coefficient {ell L beta C M z r lam : ℝ}
    (hell : 0 < ell) (_hL : 0 ≤ L) (hbeta : 0 < beta) (hC : 0 < C)
    (hlarge : 2 * (L + 1) ≤ beta * C) (hsmall : beta * M / Real.sqrt ell ≤ 1)
    (hz : C / Real.sqrt ell ≤ z) (hzM : z ≤ M)
    (hr : 0 < r) (hr1 : r ≤ 1) (hlam : 0 ≤ lam) (hlamL : lam ≤ L) :
    2 + lam * (1 + beta / Real.sqrt ell * z) ≤ beta / Real.sqrt ell * (ell * z / r) := by
  have hroot := Real.sqrt_pos.mpr hell
  have hk : 0 ≤ beta / Real.sqrt ell := (div_pos hbeta hroot).le
  have hz0 : 0 ≤ z := (div_pos hC hroot).le.trans hz
  have hb : 1 + beta / Real.sqrt ell * z ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hzM hk
    have he : beta / Real.sqrt ell * M = beta * M / Real.sqrt ell := by ring
    rw [he] at h
    linarith
  have hmu : lam * (1 + beta / Real.sqrt ell * z) ≤ 2 * L :=
    (mul_le_mul_of_nonneg_left hb hlam).trans (by linarith)
  have hid : beta / Real.sqrt ell * (ell * (C / Real.sqrt ell)) = beta * C := by
    field_simp [hroot.ne']
    nlinarith [Real.sq_sqrt hell.le]
  have hdrift : ell * z ≤ ell * z / r :=
    (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (mul_nonneg hell.le hz0) hr1)
  have hbound : beta * C ≤ beta / Real.sqrt ell * (ell * z / r) := by
    rw [← hid]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hz hell.le).trans hdrift) hk
  linarith

end HotSpots.Wing
