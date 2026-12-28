import HotSpots.Wings.Transport.BallCharacteristics
import HotSpots.Wings.Geometry.WingRadialData
import HotSpots.Core.Statistics.EmpiricalGradientLipschitz

/-! The explicit clipping flow and its quantitative comparison with the
actual wing characteristic field.  This is the concrete ODE content of
`lem:wing-flow-explicit`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter Metric
open scoped Topology NNReal BigOperators

namespace HotSpots.Wing

variable {n : ℕ}

theorem excessSum_eq_average (hn : 0 < n) (c : ℝ) :
    excessSum (n := n) c = fun y => c * (n : ℝ) * Empirical.average Clipping.excess y := by
  funext y
  simp only [excessSum, Empirical.average]
  field_simp

theorem gradient_excessSum_apply (hn : 0 < n) (c : ℝ) (y : Space n) (i : Fin n) :
    gradient (excessSum c) y i = c * Clipping.excessSlope (y i) := by
  rw [excessSum_eq_average hn]
  have hdiff : DifferentiableAt ℝ (Empirical.average (n := n) Clipping.excess) y :=
    (Empirical.average_contDiff Clipping.excess_contDiff).differentiable (by norm_num) y
  have h := hdiff.hasFDerivAt.const_mul (c * (n : ℝ))
  have hg : gradient (fun z : Space n => c * (n : ℝ) * Empirical.average Clipping.excess z) y =
      (c * (n : ℝ)) • gradient (Empirical.average Clipping.excess) y := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, h.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, real_inner_smul_left,
      inner_gradient_left]
  rw [hg, PiLp.smul_apply, smul_eq_mul,
    Empirical.gradient_average_apply (fun j => (Clipping.excess_hasDerivAt (y j)).differentiableAt),
    Clipping.excess_deriv]
  field_simp

theorem excessSlope_scalar {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    Clipping.excessSlope (Clipping.scalar a r) = a * Clipping.excessSlope r := by
  unfold Clipping.excessSlope
  rw [Clipping.scalar_comp (a := 0) ha]
  simp only [zero_mul]
  unfold Clipping.scalar
  ring

theorem clippingVectorFlow_hasDerivAt (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (y : Space n) (s : ℝ) :
    HasDerivAt (fun t => Clipping.vector (n := n) (Real.exp (-2 * c * t)) y)
      (-gradient (excessSum c) (Clipping.vector (Real.exp (-2 * c * s)) y)) s := by
  let a : ℝ → ℝ := fun t => Real.exp (-2 * c * t)
  have ha : HasDerivAt a (-2 * c * a s) s := by
    have hlin : HasDerivAt (fun t : ℝ => -2 * c * t) (-2 * c) s := by
      simpa only [Function.id_def, mul_one] using (hasDerivAt_id s).const_mul (-2 * c)
    simpa only [a, mul_comm] using hlin.exp
  have hfun : (fun t => Clipping.vector (n := n) (a t) y) =
      fun t => a t • y + (1 - a t) • Clipping.vector (n := n) 0 y := by
    funext t
    ext i
    simp only [Clipping.vector_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    unfold Clipping.scalar
    ring
  rw [show (fun t => Clipping.vector (n := n) (Real.exp (-2 * c * t)) y) =
      fun t => Clipping.vector (a t) y by rfl, hfun]
  have hd := (ha.smul_const y).add (((hasDerivAt_const s 1).sub ha).smul_const
    (Clipping.vector (n := n) 0 y))
  apply hd.congr_deriv
  ext i
  change (-2 * c * a s) * y i + (0 - -2 * c * a s) * Clipping.vector 0 y i =
    -(gradient (excessSum c) (Clipping.vector (Real.exp (-2 * c * s)) y) i)
  rw [gradient_excessSum_apply hn]
  change (-2 * c * a s) * y i + (0 - -2 * c * a s) * Clipping.scalar 0 (y i) =
    -(c * Clipping.excessSlope (Clipping.scalar (Real.exp (-2 * c * s)) (y i)))
  rw [excessSlope_scalar (Real.exp_pos _).le]
  dsimp only [a]
  unfold Clipping.excessSlope Clipping.scalar
  ring

theorem clippingVectorFlow_initial (y : Space n) :
    Clipping.vector (n := n) (Real.exp (-2 * (0 : ℝ))) y = y := by
  ext i
  simp only [Clipping.vector_apply]
  unfold Clipping.scalar
  simp

theorem clippingVectorFlow_mem_Icc {c s T : ℝ} (hc : 0 ≤ c) (hs : s ∈ Icc 0 T) :
    Real.exp (-2 * c * s) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_of_lt (Real.exp_pos _)
  · calc
      Real.exp (-2 * c * s) ≤ Real.exp 0 := Real.exp_le_exp.mpr
        (by
          have hp : 0 ≤ 2 * c * s :=
            mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hc) hs.1
          nlinarith)
      _ = 1 := Real.exp_zero

theorem gradient_excessSum_radial_nonneg (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (y : Space n) : 0 ≤ inner ℝ y (gradient (excessSum c) y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [gradient_excessSum_apply hn, RCLike.star_def, starRingEnd_apply, star_trivial]
  apply Finset.sum_nonneg
  intro i _
  have h := Clipping.excessSlope_monotone (show (0 : ℝ) ≤ |y i| from abs_nonneg _)
  by_cases hy : 0 ≤ y i
  · have hs : 0 ≤ Clipping.excessSlope (y i) := by
      simpa only [Clipping.excessSlope, Clipping.scalar_zero, sub_zero, mul_zero] using
        Clipping.excessSlope_monotone hy
    exact mul_nonneg (mul_nonneg hc hs) hy
  · have hs : Clipping.excessSlope (y i) ≤ 0 := by
      simpa only [Clipping.excessSlope, Clipping.scalar_zero, sub_zero, mul_zero] using
        Clipping.excessSlope_monotone (le_of_not_ge hy)
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hs)
      (le_of_not_ge hy)

theorem gradient_excessSum_norm_le (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (y : Space n) : ‖gradient (excessSum c) y‖ ≤ 2 * c * ‖y‖ := by
  have hv : ‖gradient (excessSum c) y‖ ≤ ‖(2 * c) • y‖ := by
    apply Clipping.norm_le_of_abs_apply_le
    intro i
    rw [gradient_excessSum_apply hn, PiLp.smul_apply, smul_eq_mul]
    simp only [abs_mul, abs_of_nonneg hc, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    have hs := Clipping.excess_deriv_bound (y i)
    rw [Clipping.excess_deriv] at hs
    calc
      c * |Clipping.excessSlope (y i)| ≤ c * (2 * |y i|) :=
        mul_le_mul_of_nonneg_left hs hc
      _ = 2 * c * |y i| := by ring
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hc)] at hv
  exact hv

theorem gradient_excessSum_lipschitz (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    LipschitzWith (⟨2 * c, mul_nonneg (by norm_num) hc⟩ : ℝ≥0)
      (gradient (excessSum (n := n) c)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hv : ‖gradient (excessSum c) x - gradient (excessSum c) y‖ ≤
      ‖(2 * c) • (x - y)‖ := by
    apply Clipping.norm_le_of_abs_apply_le
    intro i
    change |gradient (excessSum c) x i - gradient (excessSum c) y i| ≤
      |(2 * c) * (x i - y i)|
    rw [gradient_excessSum_apply hn, gradient_excessSum_apply hn, ← mul_sub]
    simp only [abs_mul, abs_of_nonneg hc, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    have h := Clipping.excessSlope_lipschitz.dist_le_mul (x i) (y i)
    simp only [Real.dist_eq, NNReal.coe_ofNat] at h
    calc
      c * |Clipping.excessSlope (x i) - Clipping.excessSlope (y i)| ≤
          c * (2 * |x i - y i|) := mul_le_mul_of_nonneg_left h hc
      _ = 2 * c * |x i - y i| := by ring
  change ‖gradient (excessSum c) x - gradient (excessSum c) y‖ ≤
    (2 * c) * ‖x - y‖
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hc)] at hv
  exact hv

theorem radial_bounds_on_closedBall (hn : 0 < n) {c m R : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hlarge : 4 * c * R ^ 2 ≤ m ^ 2) {y : Space n} (hy : y ∈ closedBall 0 R) :
    radial c m y ∈ Icc (1 / 2 : ℝ) 1 := by
  have hyR : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hy2 : ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg y]
  have hg := excessSum_le_norm_sq (n := n) hc y
  apply radial_bounds hc hm
  calc
    4 * excessSum c y ≤ 4 * (c * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hg (by norm_num)
    _ ≤ 4 * c * R ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hy2 hc
      nlinarith
    _ ≤ m ^ 2 := hlarge

theorem excessSum_lipschitzOn_closedBall (hn : 0 < n) {c R : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) :
    LipschitzOnWith (⟨2 * c * R, mul_nonneg (mul_nonneg (by norm_num) hc) hR⟩ : ℝ≥0)
      (excessSum (n := n) c) (closedBall 0 R) := by
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => (excessSum_contDiff (n := n) c).differentiable one_ne_zero x) _
      (convex_closedBall 0 R)
  intro x hx
  have he : ‖gradient (excessSum c) x‖ = ‖fderiv ℝ (excessSum c) x‖ :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.norm_map _
  have hg := (gradient_excessSum_norm_le hn hc x).trans
    (mul_le_mul_of_nonneg_left
      (show ‖x‖ ≤ R by simpa only [mem_closedBall, dist_zero_right] using hx)
      (mul_nonneg (by norm_num) hc))
  exact_mod_cast he ▸ hg

theorem radial_lipschitzOn_closedBall (hn : 0 < n) {c m R : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m) (hR : 0 ≤ R) :
    LipschitzOnWith
      (⟨4 * c * R / m ^ 2, div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) hR)
        (sq_nonneg m)⟩ : ℝ≥0)
      (radial (n := n) c m) (closedBall 0 R) := by
  have hg := excessSum_lipschitzOn_closedBall hn hc hR
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxy := hg.dist_le_mul x hx y hy
  simp only [Real.dist_eq] at hxy ⊢
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  unfold radial
  rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_of_pos hm2]
  change (2 / m ^ 2) * |excessSum c y - excessSum c x| ≤
    (4 * c * R / m ^ 2) * ‖x - y‖
  rw [abs_sub_comm]
  calc
    _ ≤ (2 / m ^ 2) * ((2 * c * R) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hxy (div_nonneg (by norm_num) hm2.le)
    _ = _ := by ring

theorem inv_sub_inv_abs_le_four {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |a⁻¹ - b⁻¹| ≤ 4 * |a - b| := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  rw [inv_sub_inv ha0.ne' hb0.ne', abs_div, abs_mul, abs_of_pos ha0, abs_of_pos hb0,
    abs_sub_comm]
  rw [div_le_iff₀ (mul_pos ha0 hb0)]
  have hab : 1 / 4 ≤ a * b := by nlinarith
  nlinarith [abs_nonneg (a - b)]

theorem exists_wingField_lipschitzOn (hn : 0 < n) {c m R : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m) (hR : 0 ≤ R) (hlarge : 4 * c * R ^ 2 ≤ m ^ 2) :
    ∃ K : ℝ≥0, (K : ℝ) = 4 * c + 32 * c ^ 2 * R ^ 2 / m ^ 2 ∧
      LipschitzOnWith K
        (fun y : Space n => (radial c m y)⁻¹ • gradient (excessSum c) y)
        (closedBall 0 R) := by
  let K0 : ℝ := 4 * c + 32 * c ^ 2 * R ^ 2 / m ^ 2
  have hK0 : 0 ≤ K0 := by dsimp only [K0]; positivity
  let K : ℝ≥0 := ⟨K0, hK0⟩
  refine ⟨K, rfl, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hrx := radial_bounds_on_closedBall hn hc hm hlarge hx
  have hry := radial_bounds_on_closedBall hn hc hm hlarge hy
  have hgrad := (gradient_excessSum_lipschitz hn hc).dist_le_mul x y
  have hgyn := (gradient_excessSum_norm_le hn hc y).trans
    (mul_le_mul_of_nonneg_left
      (show ‖y‖ ≤ R by simpa only [mem_closedBall, dist_zero_right] using hy)
      (mul_nonneg (by norm_num) hc))
  have hrad := (radial_lipschitzOn_closedBall hn hc hm hR).dist_le_mul x hx y hy
  have hinv := inv_sub_inv_abs_le_four hrx.1 hry.1
  have hinvdist : |(radial c m x)⁻¹ - (radial c m y)⁻¹| ≤
      (16 * c * R / m ^ 2) * dist x y := by
    calc
      _ ≤ 4 * |radial c m x - radial c m y| := hinv
      _ ≤ 4 * ((4 * c * R / m ^ 2) * dist x y) :=
        mul_le_mul_of_nonneg_left hrad (by norm_num)
      _ = _ := by ring
  have hix : |(radial c m x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hrx.1))]
    apply (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hrx.1)).2
    nlinarith [hrx.1]
  rw [dist_eq_norm]
  have halg : (radial c m x)⁻¹ • gradient (excessSum c) x -
      (radial c m y)⁻¹ • gradient (excessSum c) y =
      (radial c m x)⁻¹ • (gradient (excessSum c) x - gradient (excessSum c) y) +
        ((radial c m x)⁻¹ - (radial c m y)⁻¹) • gradient (excessSum c) y := by module
  rw [halg]
  calc
    _ ≤ ‖(radial c m x)⁻¹ • (gradient (excessSum c) x - gradient (excessSum c) y)‖ +
        ‖((radial c m x)⁻¹ - (radial c m y)⁻¹) • gradient (excessSum c) y‖ := norm_add_le _ _
    _ = |(radial c m x)⁻¹| * ‖gradient (excessSum c) x - gradient (excessSum c) y‖ +
        |(radial c m x)⁻¹ - (radial c m y)⁻¹| * ‖gradient (excessSum c) y‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * ((2 * c) * ‖x - y‖) +
        ((16 * c * R / m ^ 2) * ‖x - y‖) * (2 * c * R) := by
      have hgd : ‖gradient (excessSum c) x - gradient (excessSum c) y‖ ≤
          (2 * c) * ‖x - y‖ := by
        change dist (gradient (excessSum c) x) (gradient (excessSum c) y) ≤
          (2 * c) * dist x y
        exact hgrad
      have hid : |(radial c m x)⁻¹ - (radial c m y)⁻¹| ≤
          (16 * c * R / m ^ 2) * ‖x - y‖ := by simpa only [dist_eq_norm] using hinvdist
      gcongr
    _ = (K : ℝ) * ‖x - y‖ := by
      change _ = K0 * ‖x - y‖
      dsimp only [K0]
      ring

theorem wingField_error_on_closedBall (hn : 0 < n) {c m R : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m) (hR : 0 ≤ R) (hlarge : 4 * c * R ^ 2 ≤ m ^ 2)
    {y : Space n} (hy : y ∈ closedBall 0 R) :
    ‖((radial c m y)⁻¹ - 1) • gradient (excessSum c) y‖ ≤
      8 * c ^ 2 * R ^ 3 / m ^ 2 := by
  have hr := radial_bounds_on_closedBall hn hc hm hlarge hy
  have hyR : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hg := gradient_excessSum_norm_le hn hc y
  have hgin : excessSum c y ≤ c * R ^ 2 :=
    (excessSum_le_norm_sq hc y).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg y]) hc)
  have hrpos : 0 < radial c m y := lt_of_lt_of_le (by norm_num) hr.1
  have hr0 : radial c m y ≠ 0 := hrpos.ne'
  have hrad : (radial c m y)⁻¹ - 1 =
      (1 - radial c m y) / radial c m y := by field_simp
  have hinv : 0 ≤ (radial c m y)⁻¹ - 1 := by
    exact sub_nonneg.mpr ((one_le_inv₀ hrpos).2 hr.2)
  have hcoef : (radial c m y)⁻¹ - 1 ≤ 4 * c * R ^ 2 / m ^ 2 := by
    rw [hrad]
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    calc
      (1 - radial c m y) / radial c m y ≤ 2 * (1 - radial c m y) := by
        rw [div_le_iff₀ hrpos]
        have hnon : 0 ≤ 1 - radial c m y := sub_nonneg.mpr hr.2
        nlinarith [hr.1]
      _ = 4 * excessSum c y / m ^ 2 := by
        unfold radial
        ring
      _ ≤ 4 * c * R ^ 2 / m ^ 2 := by
        apply (div_le_div_iff_of_pos_right hm2).2
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left hgin (show (0 : ℝ) ≤ 4 by norm_num))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
  calc
    ((radial c m y)⁻¹ - 1) * ‖gradient (excessSum c) y‖ ≤
        (4 * c * R ^ 2 / m ^ 2) * (2 * c * R) := by
      gcongr
      exact hg.trans (mul_le_mul_of_nonneg_left hyR
        (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hc))
    _ = 8 * c ^ 2 * R ^ 3 / m ^ 2 := by ring

theorem gronwallBound_zero_le_mul_exp {K E s : ℝ}
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hs : 0 ≤ s) :
    gronwallBound 0 K E s ≤ E * s * Real.exp (K * s) := by
  by_cases hK0 : K = 0
  · subst K
    simp [gronwallBound_K0]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    rw [gronwallBound_of_K_ne_0 hK0]
    simp only [zero_mul, zero_add]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-K * s))
      (Real.exp_pos (K * s)).le
    have hprod : Real.exp (-K * s) * Real.exp (K * s) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    rw [hprod] at he
    have hsub : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by
      nlinarith [Real.exp_pos (K * s)]
    calc
      E / K * (Real.exp (K * s) - 1) ≤ E / K * (K * s * Real.exp (K * s)) :=
        mul_le_mul_of_nonneg_left hsub (div_nonneg hE hK)
      _ = E * s * Real.exp (K * s) := by field_simp

/-- Quantitative comparison between the actual backward wing flow and the
coordinate clipping flow.  `E` is the uniform size of the reciprocal-radius
perturbation times the unperturbed gradient bound. -/
theorem wingFlow_clipping_bound (hn : 0 < n) {R K E c m T : ℝ≥0}
    (hc : 0 ≤ (c : ℝ)) (hR : 0 < (R : ℝ))
    (hb : LipschitzOnWith K
      (fun y : Space n => (radial (c : ℝ) (m : ℝ) y)⁻¹ • gradient (excessSum (c : ℝ)) y)
      (closedBall 0 (R : ℝ)))
    (hfield : ∀ y ∈ closedBall (0 : Space n) (R : ℝ),
      ‖((radial (c : ℝ) (m : ℝ) y)⁻¹ - 1) • gradient (excessSum (c : ℝ)) y‖ ≤ (E : ℝ))
    (y : Space n) (hy : y ∈ closedBall 0 (R : ℝ)) {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) :
    dist ((WeakTransport.ballBackwardFlow hb T.coe_nonneg).toFun s y)
      (Clipping.vector (Real.exp (-2 * (c : ℝ) * s)) y) ≤
        (E : ℝ) * s * Real.exp ((K : ℝ) * s) := by
  let b : Space n → Space n := fun z =>
    (radial (c : ℝ) (m : ℝ) z)⁻¹ • gradient (excessSum (c : ℝ)) z
  let G := WeakTransport.ballBackwardFlow hb T.coe_nonneg
  let V : ℝ → Space n := fun t => Clipping.vector (Real.exp (-2 * (c : ℝ) * t)) y
  have hGder : ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
      HasDerivWithinAt (fun r => G.toFun r y)
        (-WeakTransport.ballExtend (R : ℝ) b (G.toFun t y)) (Icc 0 (T : ℝ)) t :=
    fun t ht => G.hasDeriv y t ht
  have hGcont : ContinuousOn (fun t => G.toFun t y) (Icc (0 : ℝ) (T : ℝ)) :=
    HasDerivWithinAt.continuousOn hGder
  have hVder : ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
      HasDerivWithinAt V (-gradient (excessSum (c : ℝ)) (V t)) (Icc 0 (T : ℝ)) t := by
    intro t ht
    exact (clippingVectorFlow_hasDerivAt hn hc y t).hasDerivWithinAt
  have hVcont : ContinuousOn V (Icc (0 : ℝ) (T : ℝ)) :=
    HasDerivWithinAt.continuousOn hVder
  have hVmem : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), V t ∈ closedBall 0 (R : ℝ) := by
    intro t ht
    exact Clipping.preserves_closedBall (clippingVectorFlow_mem_Icc hc ht) hy
  have hcompare := dist_le_of_approx_trajectories_ODE
    (v := fun _ z => -WeakTransport.ballExtend (R : ℝ) b z)
    (f := fun t => G.toFun t y) (g := V)
    (f' := fun t => -WeakTransport.ballExtend (R : ℝ) b (G.toFun t y))
    (g' := fun t => -gradient (excessSum (c : ℝ)) (V t))
    (K := K) (εf := 0) (εg := (E : ℝ)) (δ := 0)
    (a := 0) (b := (T : ℝ))
    (fun _ => (WeakTransport.ballExtend_lipschitz R.coe_nonneg hb).neg)
    hGcont
    (fun t ht => (hGder t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)))
    (fun _ _ => by simp)
    hVcont
    (fun t ht => (hVder t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)))
    (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      have hmem := hVmem t ht'
      have he := hfield (V t) hmem
      rw [WeakTransport.ballExtend_of_mem (by simpa only [mem_closedBall, dist_zero_right] using hmem)]
      change dist (-gradient (excessSum (c : ℝ)) (V t)) (-b (V t)) ≤ (E : ℝ)
      rw [dist_neg_neg, dist_eq_norm]
      have halg : gradient (excessSum (c : ℝ)) (V t) - b (V t) =
          -(((radial (c : ℝ) (m : ℝ) (V t))⁻¹ - 1) •
            gradient (excessSum (c : ℝ)) (V t)) := by
        dsimp only [b]
        module
      rw [halg, norm_neg]
      exact he)
    (by
      rw [G.initial]
      change dist y (Clipping.vector (Real.exp (-2 * (c : ℝ) * 0)) y) ≤ 0
      have hv : Clipping.vector (n := n) (Real.exp (-2 * (c : ℝ) * 0)) y = y := by
        ext i
        simp [Clipping.scalar]
      rw [hv, dist_self]) s hs
  apply hcompare.trans
  simpa only [sub_zero, zero_add] using
    gronwallBound_zero_le_mul_exp K.coe_nonneg E.coe_nonneg hs.1

/-- The actual wing field has one Lipschitz constant independent of `m`
once the radius factor is bounded below by `1/2`. -/
theorem wingField_lipschitzOn_uniform (hn : 0 < n) {c m R : ℝ≥0}
    (hm : 0 < (m : ℝ)) (hlarge : 4 * (c : ℝ) * (R : ℝ) ^ 2 ≤ (m : ℝ) ^ 2) :
    LipschitzOnWith (12 * c)
      (fun y : Space n => (radial (c : ℝ) (m : ℝ) y)⁻¹ • gradient (excessSum (c : ℝ)) y)
      (closedBall 0 (R : ℝ)) := by
  obtain ⟨K, hKeq, hK⟩ :=
    exists_wingField_lipschitzOn hn c.coe_nonneg hm R.coe_nonneg hlarge
  apply hK.weaken
  apply NNReal.coe_le_coe.mp
  rw [hKeq]
  norm_num only [NNReal.coe_mul, NNReal.coe_ofNat]
  have hm2 : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm
  have hterm : 32 * (c : ℝ) ^ 2 * (R : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 8 * (c : ℝ) := by
    rw [div_le_iff₀ hm2]
    nlinarith [c.coe_nonneg]
  linarith

/-- All geometric and ODE premises for the explicit wing flow, with a
uniform field constant and an explicit error tending to zero as `m → ∞`. -/
theorem actual_wingFlow_explicit (hn : 0 < n) {c m R T : ℝ≥0}
    (hm : 0 < (m : ℝ)) (hR : 0 < (R : ℝ))
    (hlarge : 4 * (c : ℝ) * (R : ℝ) ^ 2 ≤ (m : ℝ) ^ 2) :
    let b : Space n → Space n := fun y =>
      (radial (c : ℝ) (m : ℝ) y)⁻¹ • gradient (excessSum (c : ℝ)) y
    let L : ℝ≥0 := 12 * c
    let E : ℝ≥0 := 8 * c ^ 2 * R ^ 3 / m ^ 2
    ∃ hb : LipschitzOnWith L b (closedBall 0 (R : ℝ)),
      (∀ y ∈ closedBall (0 : Space n) (R : ℝ),
        radial (c : ℝ) (m : ℝ) y ∈ Icc (1 / 2 : ℝ) 1) ∧
      (∀ y ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ y (b y)) ∧
      ∀ y ∈ closedBall (0 : Space n) (R : ℝ), ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
        dist ((WeakTransport.ballBackwardFlow hb T.coe_nonneg).toFun s y)
          (Clipping.vector (Real.exp (-2 * (c : ℝ) * s)) y) ≤
            (E : ℝ) * s * Real.exp ((L : ℝ) * s) := by
  dsimp only
  let L : ℝ≥0 := 12 * c
  let E : ℝ≥0 := 8 * c ^ 2 * R ^ 3 / m ^ 2
  have hb : LipschitzOnWith L
      (fun y : Space n =>
        (radial (c : ℝ) (m : ℝ) y)⁻¹ • gradient (excessSum (c : ℝ)) y)
      (closedBall 0 (R : ℝ)) := by
    simpa only [L] using wingField_lipschitzOn_uniform hn hm hlarge
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro y hy
    exact radial_bounds_on_closedBall hn c.coe_nonneg hm hlarge hy
  · intro y hy
    have hr := radial_bounds_on_closedBall hn c.coe_nonneg hm hlarge hy
    have hrad : 0 ≤ (radial (c : ℝ) (m : ℝ) y)⁻¹ :=
      (inv_nonneg.mpr (le_trans (by norm_num) hr.1))
    rw [inner_smul_right]
    exact mul_nonneg hrad (gradient_excessSum_radial_nonneg hn c.coe_nonneg y)
  · intro y hy s hs
    apply wingFlow_clipping_bound hn c.coe_nonneg hR hb _ y hy hs
    intro z hz
    change ‖((radial (c : ℝ) (m : ℝ) z)⁻¹ - 1) •
      gradient (excessSum (c : ℝ)) z‖ ≤
        8 * (c : ℝ) ^ 2 * (R : ℝ) ^ 3 / (m : ℝ) ^ 2
    exact wingField_error_on_closedBall hn c.coe_nonneg hm R.coe_nonneg hlarge hz

/-- Applying a Lipschitz profile to the actual wing flow preserves the
explicit clipping error.  This is the quantitative profile estimate used in
the identification of the actual wing limit. -/
theorem actual_wingFlow_profile_error (hn : 0 < n) {c m R T Q : ℝ≥0}
    (hm : 0 < (m : ℝ)) (hR : 0 < (R : ℝ))
    (hlarge : 4 * (c : ℝ) * (R : ℝ) ^ 2 ≤ (m : ℝ) ^ 2)
    {q : Space n → ℝ} (hq : LipschitzOnWith Q q (closedBall 0 (R : ℝ))) :
    let b : Space n → Space n := fun y =>
      (radial (c : ℝ) (m : ℝ) y)⁻¹ • gradient (excessSum (c : ℝ)) y
    let L : ℝ≥0 := 12 * c
    let E : ℝ≥0 := 8 * c ^ 2 * R ^ 3 / m ^ 2
    ∃ hb : LipschitzOnWith L b (closedBall 0 (R : ℝ)),
      (∀ y ∈ closedBall (0 : Space n) (R : ℝ),
        radial (c : ℝ) (m : ℝ) y ∈ Icc (1 / 2 : ℝ) 1) ∧
      (∀ y ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ y (b y)) ∧
      ∀ y ∈ closedBall (0 : Space n) (R : ℝ), ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
        |q ((WeakTransport.ballBackwardFlow hb T.coe_nonneg).toFun s y) -
            q (Clipping.vector (Real.exp (-2 * (c : ℝ) * s)) y)| ≤
          (Q : ℝ) * ((E : ℝ) * s * Real.exp ((L : ℝ) * s)) := by
  dsimp only
  obtain ⟨hb, hr, hrad, hflow⟩ :=
    actual_wingFlow_explicit hn hm hR hlarge (T := T)
  refine ⟨hb, hr, hrad, ?_⟩
  intro y hy s hs
  have hflowMem :
      (WeakTransport.ballBackwardFlow hb T.coe_nonneg).toFun s y ∈
        closedBall (0 : Space n) (R : ℝ) :=
    WeakTransport.ballBackwardFlow_maps_closedBall hR hb hrad T.coe_nonneg hs hy
  have hfactor : Real.exp (-2 * (c : ℝ) * s) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) c.coe_nonneg) hs.1
  have hclipMem : Clipping.vector (Real.exp (-2 * (c : ℝ) * s)) y ∈
      closedBall (0 : Space n) (R : ℝ) :=
    Clipping.preserves_closedBall hfactor hy
  have hqdist := hq.dist_le_mul _ hflowMem _ hclipMem
  rw [Real.dist_eq] at hqdist
  exact hqdist.trans (mul_le_mul_of_nonneg_left (hflow y hy s hs) Q.coe_nonneg)

theorem clippingFactor_eq_rpow {astar s : ℝ} (ha : 0 < astar) :
    Real.exp (-2 * (-Real.log astar / 2) * s) = astar ^ s := by
  rw [Real.rpow_def_of_pos ha]
  congr 1
  ring

theorem wingFlowError_tendsto (c R : ℝ) :
    Tendsto (fun m : ℕ => 8 * c ^ 2 * R ^ 3 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
  simpa only [Nat.cast_pow] using tendsto_const_div_pow (8 * c ^ 2 * R ^ 3) 2 (by norm_num)

end HotSpots.Wing
