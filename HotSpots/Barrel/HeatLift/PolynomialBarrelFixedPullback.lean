import HotSpots.Barrel.HeatLift.PolynomialBarrelUniformTrace
import HotSpots.Barrel.HeatLift.DetailedHeatLift

/-! The fixed compact pullback for the polynomial barrels and the uniform
convergence of their radial heat times. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)

/-- The fixed compact profile cylinder used for every fiber dimension. -/
def fixedPullback (_B : PolynomialBase D) : Set (Space k × ℝ) :=
  closure D ×ˢ Icc 0 1

/-- The radial time at a point of the fixed profile cylinder. -/
def pullbackTime (p : ℕ) (T : ℝ) (R : Space k → ℝ)
    (z : Space k × ℝ) : ℝ :=
  T - (R z.1 * z.2) ^ 2 / (2 * p)

/-- The limiting radial time on the fixed profile cylinder. -/
def limitTime (T : ℝ) (z : Space k × ℝ) : ℝ := T * (1 - z.2 ^ 2)

theorem pullbackTime_continuousOn {T : ℝ} (p : ℕ) :
    ContinuousOn (pullbackTime p T (radius p T B.potential))
      (fixedPullback B) := by
  have hR : ContinuousOn
      (fun z : Space k × ℝ => radius p T B.potential z.1)
      (fixedPullback B) :=
    (radius_continuousOn p T B.continuous).comp continuousOn_fst
      (fun z hz => hz.1)
  exact continuousOn_const.sub ((hR.mul continuousOn_snd).pow 2 |>.div_const _)

theorem limitTime_continuousOn (T : ℝ) :
    ContinuousOn (limitTime T) (fixedPullback B) := by
  change ContinuousOn (fun z : Space k × ℝ => T * (1 - z.2 ^ 2))
    (fixedPullback B)
  fun_prop

theorem fixedPullback_compact : IsCompact (fixedPullback B) :=
  B.domain.2.2.1.isCompact_closure.prod isCompact_Icc

theorem fixedPullback_nonempty : (fixedPullback B).Nonempty := by
  obtain ⟨x, hx⟩ := B.domain.1
  exact ⟨(x, 0), subset_closure hx, by norm_num⟩

theorem limitTime_nonneg {T : ℝ} (hT : 0 ≤ T) {z : Space k × ℝ}
    (hz : z ∈ fixedPullback B) : 0 ≤ limitTime T z := by
  dsimp only [fixedPullback] at hz
  dsimp only [limitTime]
  have hs : z.2 ^ 2 ≤ 1 := by
    simpa only [one_pow] using
      (sq_le_sq₀ hz.2.1 (by norm_num)).mpr hz.2.2
  positivity

theorem limitTime_le {T : ℝ} (hT : 0 ≤ T) {z : Space k × ℝ}
    (hz : z ∈ fixedPullback B) : limitTime T z ≤ T := by
  dsimp only [fixedPullback] at hz
  dsimp only [limitTime]
  have hs : 0 ≤ z.2 ^ 2 := sq_nonneg _
  nlinarith

theorem pullbackTime_formula {T : ℝ} (hT : 0 < T) (p : ℕ) (hp : 0 < p)
    {z : Space k × ℝ} :
    pullbackTime p T (radius p T B.potential) z =
      T - T * (1 - B.potential z.1 / p) ^ 2 * z.2 ^ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsqrt : Real.sqrt (2 * T * p) ^ 2 = 2 * T * p :=
    Real.sq_sqrt (by positivity)
  dsimp only [pullbackTime, radius]
  rw [mul_pow, mul_pow, hsqrt]
  field_simp

theorem pullbackTime_nonneg {T : ℝ} (hT : 0 < T) (p : ℕ) (hp : 0 < p)
    (hMp : 2 * B.M < (p : ℝ))
    {z : Space k × ℝ} (hz : z ∈ fixedPullback B) :
    0 ≤ pullbackTime p T (radius p T B.potential) z := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hR0 : 0 ≤ radius p T B.potential z.1 := by
    exact (radius_pos hp hT B.M_nonneg hMp (B.bounds z.1 hz.1).2).le
  have hR : radius p T B.potential z.1 ≤ Real.sqrt (2 * T * p) :=
    radius_le_scale p T (B.bounds z.1 hz.1).1
  have hs0 : 0 ≤ z.2 := hz.2.1
  have hs1 : z.2 ≤ 1 := hz.2.2
  have hprod : radius p T B.potential z.1 * z.2 ≤ Real.sqrt (2 * T * p) :=
    (mul_le_mul hR hs1 hs0 (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  have hsq := pow_le_pow_left₀ (mul_nonneg hR0 hs0) hprod 2
  have hsqrt : Real.sqrt (2 * T * p) ^ 2 = 2 * T * p :=
    Real.sq_sqrt (by positivity)
  rw [hsqrt] at hsq
  dsimp only [pullbackTime]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by positivity : 0 < 2 * (p : ℝ))).mpr
  nlinarith

theorem pullbackTime_le {T : ℝ} (hT : 0 ≤ T) (p : ℕ)
    (z : Space k × ℝ) : pullbackTime p T (radius p T B.potential) z ≤ T := by
  dsimp only [pullbackTime]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))

theorem pullbackTime_error {T : ℝ} (hT : 0 < T) (p : ℕ) (hp : 0 < p)
    (hMp : 2 * B.M < (p : ℝ)) {z : Space k × ℝ}
    (hz : z ∈ fixedPullback B) :
    |pullbackTime p T (radius p T B.potential) z - limitTime T z| ≤
      2 * T * B.M / p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hU0 := (B.bounds z.1 hz.1).1
  have hUM := (B.bounds z.1 hz.1).2
  have hM0 := B.M_nonneg
  have hs0 : 0 ≤ z.2 := hz.2.1
  have hs1 : z.2 ≤ 1 := hz.2.2
  have hsSq : z.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.2]
  have ha0 : 0 ≤ B.potential z.1 / p := div_nonneg hU0 hpR.le
  have haHalf : B.potential z.1 / p < 1 / 2 := by
    apply (div_lt_iff₀ hpR).mpr
    linarith
  have hfactor0 : 0 ≤ 1 - (1 - B.potential z.1 / p) ^ 2 := by
    nlinarith [sq_nonneg (B.potential z.1 / p)]
  have hfactor : 1 - (1 - B.potential z.1 / p) ^ 2 ≤ 2 * B.M / p := by
    have haM : B.potential z.1 / p ≤ B.M / p :=
      div_le_div_of_nonneg_right hUM hpR.le
    have hfirst : 1 - (1 - B.potential z.1 / p) ^ 2 ≤
        2 * (B.potential z.1 / p) := by
      nlinarith [sq_nonneg (B.potential z.1 / p)]
    have hsecond : 2 * (B.potential z.1 / p) ≤ 2 * (B.M / p) :=
      mul_le_mul_of_nonneg_left haM (by norm_num)
    calc
      _ ≤ 2 * (B.potential z.1 / p) := hfirst
      _ ≤ 2 * (B.M / p) := hsecond
      _ = 2 * B.M / p := by ring
  rw [pullbackTime_formula B hT p hp]
  dsimp only [limitTime]
  have heq :
      (T - T * (1 - B.potential z.1 / p) ^ 2 * z.2 ^ 2) -
          T * (1 - z.2 ^ 2) =
        T * z.2 ^ 2 * (1 - (1 - B.potential z.1 / p) ^ 2) := by ring
  rw [heq, abs_of_nonneg (mul_nonneg (mul_nonneg hT.le (sq_nonneg _)) hfactor0)]
  calc
    T * z.2 ^ 2 * (1 - (1 - B.potential z.1 / p) ^ 2) ≤
        T * 1 * (2 * B.M / p) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsSq hT.le) hfactor hfactor0
        (mul_nonneg hT.le (by norm_num))
    _ = 2 * T * B.M / p := by ring

theorem pullbackTime_tendsto_uniformly {T : ℝ} (hT : 0 < T)
    {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (hMp : ∀ n, 2 * B.M < (p n : ℝ))
    (hpTop : Tendsto p atTop atTop) :
    TendstoUniformlyOn
      (fun n => pullbackTime (p n) T (radius (p n) T B.potential))
      (limitTime T) atTop (fixedPullback B) := by
  have herr : Tendsto (fun n => 2 * T * B.M / (p n : ℝ)) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * T * B.M)).comp hpTop
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [herr.eventually (eventually_lt_nhds hε)] with n hn
  intro z hz
  rw [Real.dist_eq]
  rw [abs_sub_comm]
  exact (pullbackTime_error B hT (p n) (hp n) (hMp n) hz).trans_lt hn

end HotSpots.Barrel.PolynomialBase
