import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! The squared positive-part norm is differentiable on the actual real L2
space. The quadratic remainder also handles the scalar corner at zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace HotSpots.OrderL2

theorem positive_square_remainder (a b : ℝ) :
    |(max (a + b) 0) ^ 2 - (max a 0) ^ 2 - 2 * (max a 0 * b)| ≤ b ^ 2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    by_cases hab : 0 ≤ a + b
    · rw [max_eq_left hab, abs_le]
      constructor <;> nlinarith [sq_nonneg b]
    · rw [max_eq_right (le_of_not_ge hab), abs_le]
      have hp := mul_nonneg ha (neg_nonneg.mpr (le_of_not_ge hab))
      constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  · rw [max_eq_right (le_of_not_ge ha)]
    by_cases hab : 0 ≤ a + b
    · rw [max_eq_left hab, abs_le]
      have hp := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hab
      constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
    · rw [max_eq_right (le_of_not_ge hab)]
      simpa using sq_nonneg b

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def posPartSquare (q : Lp ℝ 2 μ) : ℝ := ‖Lp.posPart q‖ ^ 2

theorem posPartSquare_continuous : Continuous (posPartSquare (μ := μ)) :=
  Lp.continuous_posPart.norm.pow 2

theorem posPartSquare_integral (q : Lp ℝ 2 μ) :
    posPartSquare q = ∫ x, (max (q x) 0) ^ 2 ∂μ := by
  rw [posPartSquare, BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart q] with x hx
  simp only [hx, Real.norm_eq_abs, sq_abs]

theorem posPartSquare_remainder (q h : Lp ℝ 2 μ) :
    |posPartSquare (q + h) - posPartSquare q - 2 * inner ℝ (Lp.posPart q) h| ≤ ‖h‖ ^ 2 := by
  have hq : MemLp (fun x => max (q x) 0) 2 μ := (Lp.memLp q).pos_part
  have hqh : MemLp (fun x => max (q x + h x) 0) 2 μ :=
    ((Lp.memLp q).add (Lp.memLp h)).pos_part
  have hiq := hq.integrable_sq
  have hiqh := hqh.integrable_sq
  have hip := (hq.integrable_mul (Lp.memLp h)).const_mul (2 : ℝ)
  have hs : posPartSquare (q + h) = ∫ x, (max (q x + h x) 0) ^ 2 ∂μ := by
    rw [posPartSquare_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add q h] with x hx
    simp only [hx, Pi.add_apply]
  have hi : inner ℝ (Lp.posPart q) h = ∫ x, max (q x) 0 * h x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_posPart q] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  let r : α → ℝ := fun x =>
    (max (q x + h x) 0) ^ 2 - (max (q x) 0) ^ 2 - 2 * (max (q x) 0 * h x)
  have hir : Integrable r μ := (hiqh.sub hiq).sub hip
  have he : posPartSquare (q + h) - posPartSquare q - 2 * inner ℝ (Lp.posPart q) h =
      ∫ x, r x ∂μ := by
    rw [hs, posPartSquare_integral, hi]
    symm
    simpa only [r, Pi.sub_apply, Pi.mul_apply, integral_sub hiqh hiq, integral_const_mul] using!
      (integral_sub (hiqh.sub hiq) hip)
  rw [he]
  calc
    |∫ x, r x ∂μ| = ‖∫ x, r x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖r x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (h x) ^ 2 ∂μ := by
      apply integral_mono_ae hir.norm (Lp.memLp h).integrable_sq
      exact Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, r] using positive_square_remainder (q x) (h x)
    _ = ‖h‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (BoundedWeight.l2_norm_sq_integral h).symm

theorem posPartSquare_hasFDerivAt (q : Lp ℝ 2 μ) :
    HasFDerivAt posPartSquare ((2 : ℝ) • innerSL ℝ (Lp.posPart q)) q := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  have hb : (fun h : Lp ℝ 2 μ => posPartSquare (q + h) - posPartSquare q -
      ((2 : ℝ) • innerSL ℝ (Lp.posPart q)) h) =O[𝓝 0] fun h => ‖h‖ ^ 2 := by
    apply IsBigO.of_norm_le
    intro h
    simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
      Real.norm_eq_abs] using posPartSquare_remainder q h
  exact hb.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

theorem posPartSquare_hasDerivAt {q : ℝ → Lp ℝ 2 μ} {q' : Lp ℝ 2 μ} {t : ℝ}
    (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => posPartSquare (q s)) (2 * inner ℝ (Lp.posPart (q t)) q') t := by
  simpa only [Function.comp_def, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply] using! (posPartSquare_hasFDerivAt (q t)).comp_hasDerivAt t hq

end HotSpots.OrderL2
