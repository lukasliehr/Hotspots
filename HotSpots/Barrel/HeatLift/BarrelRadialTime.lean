import HotSpots.Barrel.OuterTrace.BarrelExponentialCalculus

/-! The exact radial time map and its positive shifted cylinder geometry. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal ContDiff

namespace HotSpots.Barrel
variable {p : ℕ}

def radialTime (p : ℕ) (T : ℝ) (w : Space p) : ℝ :=
  T - ‖w‖ ^ 2 / (2 * (p : ℝ))

theorem radialTime_contDiff (p : ℕ) (T : ℝ) :
    ContDiff ℝ ∞ (radialTime p T) := by
  unfold radialTime
  exact contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)

theorem radialTime_hasFDerivAt (hp : 0 < p) (T : ℝ) (w : Space p) :
    HasFDerivAt (radialTime p T) ((-1 / (p : ℝ)) • innerSL ℝ w) w := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hh := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_smul
    (-(2 * (p : ℝ))⁻¹)).const_add T
  have hlin : (-(2 * (p : ℝ))⁻¹) • (2 • innerSL ℝ w) =
      (-1 / (p : ℝ)) • innerSL ℝ w := by
    ext v
    simp [two_smul, smul_eq_mul]
    field_simp [hp']
    <;> ring
  rw [hlin] at hh
  have hfun : (fun x : Space p => T + (-(2 * (p : ℝ))⁻¹ •
      fun y : Space p => ‖y‖ ^ 2) x) = radialTime p T := by
    funext y
    simp only [radialTime, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun] at hh
  exact hh

theorem radialTime_gradient (hp : 0 < p) (T : ℝ) (w : Space p) :
    gradient (radialTime p T) w = (-1 / (p : ℝ)) • w := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,(radialTime_hasFDerivAt hp T w).fderiv,real_inner_smul_left]
  rfl

theorem radialTime_lipschitz (hp : 0 < p) (T : ℝ) (r : ℝ≥0) :
    LipschitzOnWith (r / (p : ℝ≥0)) (radialTime p T) (closedBall 0 (r : ℝ)) := by
  apply Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun w _ => (radialTime_hasFDerivAt hp T w).hasFDerivWithinAt) _ (convex_closedBall _ _)
  intro w hw
  have hwr : ‖w‖ ≤ (r : ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hw
  have hn : ‖(-1 / (p : ℝ)) • innerSL ℝ w‖ ≤ (r : ℝ) / (p : ℝ) := by
    rw [norm_smul,norm_div,norm_neg,norm_one,Real.norm_of_nonneg (Nat.cast_nonneg p),
      innerSL_apply_norm]
    simpa only [one_div,div_eq_mul_inv,mul_one,mul_comm] using
      mul_le_mul_of_nonneg_left hwr (inv_nonneg.mpr (Nat.cast_nonneg p))
  exact_mod_cast hn

theorem radialTime_mem_strip (hp : 0 < p) (T a : ℝ) {w : Space p}
    (hw : ‖w‖ ^ 2 ≤ 2 * (p : ℝ) * (T + a)) :
    radialTime p T w ∈ Icc (-a) T := by
  have hp2 : 0 < 2 * (p : ℝ) := mul_pos (by norm_num) (by exact_mod_cast hp)
  have hd : ‖w‖ ^ 2 / (2 * (p : ℝ)) ≤ T + a :=
    (div_le_iff₀ hp2).mpr (by nlinarith only [hw])
  have hn : 0 ≤ ‖w‖ ^ 2 / (2 * (p : ℝ)) := div_nonneg (sq_nonneg _) hp2.le
  change -a ≤ T - ‖w‖ ^ 2 / (2 * (p : ℝ)) ∧ T - ‖w‖ ^ 2 / (2 * (p : ℝ)) ≤ T
  constructor <;> linarith

theorem exists_enlarged_time_ball (hp : 0 < p) {T eps : ℝ} (hT : 0 < T) (heps : 0 < eps) :
    ∃ r : ℝ≥0, Real.sqrt (2 * T * p) < (r : ℝ) ∧
      MapsTo (radialTime p T) (closedBall 0 (r : ℝ)) (Icc (-eps / 2) T) := by
  let r : ℝ≥0 := ⟨Real.sqrt (2 * (p : ℝ) * (T + eps / 2)),Real.sqrt_nonneg _⟩
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hrad : 0 ≤ 2 * (p : ℝ) * (T + eps / 2) := by positivity
  refine ⟨r, ?_, ?_⟩
  · change Real.sqrt (2 * T * p) < Real.sqrt (2 * (p : ℝ) * (T + eps / 2))
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  · intro w hw
    have hwr : ‖w‖ ≤ (r : ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hw
    have hs : ‖w‖ ^ 2 ≤ 2 * (p : ℝ) * (T + eps / 2) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hwr 2
      change ‖w‖ ^ 2 ≤ Real.sqrt (2 * (p : ℝ) * (T + eps / 2)) ^ 2 at h
      rwa [Real.sq_sqrt hrad] at h
    simpa only [neg_div] using radialTime_mem_strip hp T (eps / 2) hs

end HotSpots.Barrel
