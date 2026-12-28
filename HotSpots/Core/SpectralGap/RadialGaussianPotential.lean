import HotSpots.Core.SpectralGap.RadialGaussianMeasure

/-! The smooth radial potential on every positive truncated interval. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.RadialGaussian

def potential (n : ℕ) (x : ℝ) : ℝ := x ^ 2 - (n - 1 : ℕ) * Real.log x

def potentialSlope (n : ℕ) (x : ℝ) : ℝ := 2 * x - (n - 1 : ℕ) * x⁻¹

theorem density_eq_exp_potential (n : ℕ) {x : ℝ} (hx : 0 < x) :
    density n x = Real.exp (-potential n x) := by
  rw [potential, neg_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hx, div_eq_mul_inv]
  rw [← Real.exp_neg]
  rfl

theorem potential_hasDerivAt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (potential n) (potentialSlope n x) x := by
  convert! ((hasDerivAt_id x).pow 2).sub ((Real.hasDerivAt_log hx.ne').const_mul ((n - 1 : ℕ) : ℝ)) using 1
  simp only [potentialSlope, id_eq, mul_one]
  ring

theorem potentialSlope_hasDerivAt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (potentialSlope n) (2 + (n - 1 : ℕ) / x ^ 2) x := by
  convert! ((hasDerivAt_id x).const_mul 2).sub
    (((hasDerivAt_id x).inv hx.ne').const_mul ((n - 1 : ℕ) : ℝ)) using 1
  simp only [id_eq, mul_one]
  field_simp
  ring

theorem potential_contDiffOn (n : ℕ) {ε R : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 2 (potential n) (Icc ε R) := by
  exact (contDiffOn_id.pow 2).sub (contDiffOn_const.mul
    (contDiffOn_id.log (fun x hx => (hε.trans_le hx.1).ne')))

theorem potential_second_derivWithin (n : ℕ) {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {x : ℝ} (hx : x ∈ Icc ε R) :
    derivWithin (derivWithin (potential n) (Icc ε R)) (Icc ε R) x =
      2 + (n - 1 : ℕ) / x ^ 2 := by
  have he : EqOn (derivWithin (potential n) (Icc ε R)) (potentialSlope n) (Icc ε R) := by
    intro y hy
    exact (potential_hasDerivAt n (hε.trans_le hy.1)).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hεR).uniqueDiffWithinAt hy)
  rw [derivWithin_congr he (he hx)]
  exact (potentialSlope_hasDerivAt n (hε.trans_le hx.1)).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc hεR).uniqueDiffWithinAt hx)

theorem potential_curvature (n : ℕ) {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (x : ℝ) (hx : x ∈ Icc ε R) :
    2 ≤ derivWithin (derivWithin (potential n) (Icc ε R)) (Icc ε R) x := by
  rw [potential_second_derivWithin n hε hεR hx]
  exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end HotSpots.RadialGaussian
