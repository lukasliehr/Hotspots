import HotSpots.Sobolev.Calculus.LevelSetRegularization

/-! Smooth absolute-value regularizations and their bounded derivatives.
The real sign coefficient is x / |x|, including value zero at zero. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.AbsoluteValue

def signum (x : ℝ) : ℝ := x / |x|

theorem signum_zero : signum 0 = 0 := by simp [signum]

theorem signum_pos {x : ℝ} (hx : 0 < x) : signum x = 1 := by
  rw [signum, abs_of_pos hx, div_self hx.ne']

theorem signum_neg {x : ℝ} (hx : x < 0) : signum x = -1 := by
  rw [signum, abs_of_neg hx]
  rw [div_neg, div_self hx.ne]

theorem signum_norm_le (x : ℝ) : ‖signum x‖ ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [signum_neg hx]; norm_num
  · rw [hx, signum_zero]; norm_num
  · rw [signum_pos hx]; norm_num

theorem signum_continuousAt {x : ℝ} (hx : x ≠ 0) : ContinuousAt signum x :=
  continuousAt_id.div continuousAt_id.abs (abs_ne_zero.mpr hx)

theorem signum_measurable : Measurable signum := measurable_id.div measurable_id.abs

def regularize (δ x : ℝ) : ℝ := Real.sqrt (x ^ 2 + δ ^ 2)

def coefficient (δ x : ℝ) : ℝ := x / regularize δ x

theorem regularize_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 < regularize δ x := by
  unfold regularize
  positivity

theorem regularize_smooth {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (regularize δ) :=
  (contDiff_id.pow 2 |>.add contDiff_const).sqrt (fun _ => by positivity)

theorem regularize_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (regularize δ) (coefficient δ x) x := by
  have hp : HasDerivAt (fun t : ℝ => t ^ 2 + δ ^ 2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 x).add_const (δ ^ 2)
  have h : HasDerivAt (regularize δ) ((2 * x) / (2 * regularize δ x)) x := by
    convert hp.sqrt (by positivity : x ^ 2 + δ ^ 2 ≠ 0) using 1 <;> rfl
  have he : (2 * x) / (2 * regularize δ x) = coefficient δ x := by
    unfold coefficient
    ring
  rw [he] at h
  exact h

theorem regularize_deriv {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (regularize δ) x = coefficient δ x := (regularize_hasDerivAt hδ x).deriv

theorem regularize_bounds {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x| ≤ regularize δ x ∧ regularize δ x ≤ |x| + δ := by
  have hs : (regularize δ x) ^ 2 = x ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hp := (regularize_pos hδ x).le
  constructor <;> nlinarith [abs_nonneg x, sq_abs x, mul_nonneg (abs_nonneg x) hδ.le]

theorem coefficient_norm_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : ‖coefficient δ x‖ ≤ 1 := by
  rw [coefficient, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (regularize_pos hδ x)]
  exact (div_le_one (regularize_pos hδ x)).mpr (regularize_bounds hδ x).1

theorem regularize_deriv_norm_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ‖deriv (regularize δ) x‖ ≤ 1 := by
  rw [regularize_deriv hδ]
  exact coefficient_norm_le hδ x

theorem regularize_norm_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ‖regularize δ x‖ ≤ |x| + δ := by
  rw [Real.norm_eq_abs, abs_of_pos (regularize_pos hδ x)]
  exact (regularize_bounds hδ x).2

theorem regularize_tendsto (x : ℝ) :
    Tendsto (fun n => regularize (LevelSet.scale n) x) atTop (𝓝 |x|) := by
  have h := ((tendsto_const_nhds (x := x ^ 2)).add (LevelSet.scale_tendsto.pow 2)).sqrt
  change Tendsto (fun n => regularize (LevelSet.scale n) x) atTop (𝓝 (Real.sqrt (x ^ 2 + 0 ^ 2))) at h
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs] using h

theorem coefficient_tendsto (x : ℝ) :
    Tendsto (fun n => coefficient (LevelSet.scale n) x) atTop (𝓝 (signum x)) := by
  by_cases hx : x = 0
  · subst x
    simp only [coefficient, zero_div, signum_zero]
    exact tendsto_const_nhds
  · have h := (tendsto_const_nhds (x := x)).div (regularize_tendsto x) (abs_ne_zero.mpr hx)
    change Tendsto (fun n => coefficient (LevelSet.scale n) x) atTop (𝓝 (signum x)) at h
    exact h

end HotSpots.AbsoluteValue
