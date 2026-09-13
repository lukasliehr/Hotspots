import HotSpots.Foundations.CoreParameterC11
import HotSpots.Foundations.CylinderTransverseDerivative

/-! The actual cutoff equals the cold drift throughout a quantitative neighborhood. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set Metric
open scoped NNReal
namespace HotSpots.CoreCold
open CoreStatistics CoreParameter

def cold {n : ℕ} (ψ : ℝ → ℝ) (c d : ℝ) (y : Space n) : Prop :=
  2 ≤ statistics ψ y 0 ∨ c / 2 ≤ statistics ψ y 1 ∨ statistics ψ y 2 ≤ d / 3

def coefficient (L : ℝ≥0) (c d : ℝ) : ℝ :=
  (firstScale 2 L / CoreCutoff.radius c d) ^ 2

theorem coefficient_nonneg (L : ℝ≥0) (c d : ℝ) : 0 ≤ coefficient L c d := sq_nonneg _

theorem plateau_of_distance {n : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {L : ℝ≥0} (hL : ∀ r, |deriv ψ r| ≤ (L : ℝ)) (hn : 0 < n)
    {β c d b : ℝ} (hβ : 0 < β) (hc : 0 < c) (hd : 0 < d)
    {y z : Space n} (hy : y ∈ closedBall 0 (2 * Real.sqrt n))
    (hz : z ∈ closedBall 0 (2 * Real.sqrt n)) (hyc : cold ψ c d y)
    (hclose : firstScale 2 L / Real.sqrt n * ‖z - y‖ < CoreCutoff.radius c d) :
    parameter ψ β d b z = b := by
  have hl := (lipschitzOn_closedBall hψ hL hn (by norm_num : (0 : ℝ) ≤ 2)).dist_le_mul z hz y hy
  change dist (statistics ψ z) (statistics ψ y) ≤ firstScale 2 L / Real.sqrt n * dist z y at hl
  rw [dist_eq_norm, dist_eq_norm] at hl
  have he : CoreCutoff.theta β d (statistics ψ z) = 1 := by
    apply CoreCutoff.one_on_coordinate_box hβ hd hc hyc
    intro i
    have hi : |statistics ψ z i - statistics ψ y i| ≤ ‖statistics ψ z - statistics ψ y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (statistics ψ z - statistics ψ y) i
    exact (hi.trans hl).trans_lt hclose
  simp only [parameter, he, mul_one]
  ring

theorem quadratic_gap {n : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {L : ℝ≥0} (hL : ∀ r, |deriv ψ r| ≤ (L : ℝ)) (hn : 0 < n)
    {β c d b : ℝ} (hβ : 0 < β) (hc : 0 < c) (hd : 0 < d)
    {y z : Space n} (hy : y ∈ closedBall 0 (2 * Real.sqrt n))
    (hz : z ∈ closedBall 0 (2 * Real.sqrt n)) (hyc : cold ψ c d y)
    (hne : parameter ψ β d b z ≠ b) :
    1 ≤ coefficient L c d / n * ‖z - y‖ ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hr := CoreCutoff.radius_pos hc hd
  have hg : CoreCutoff.radius c d ≤ firstScale 2 L / Real.sqrt n * ‖z - y‖ := by
    by_contra! h
    exact hne (plateau_of_distance hψ hL hn hβ hc hd hy hz hyc h)
  have hg' : CoreCutoff.radius c d * Real.sqrt n ≤ firstScale 2 L * ‖z - y‖ := by
    apply (le_div_iff₀ hs).mp
    simpa only [div_mul_eq_mul_div] using hg
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ CoreCutoff.radius c d * Real.sqrt n)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr hg'
  rw [mul_pow, mul_pow, Real.sq_sqrt hnR.le] at hsq
  unfold coefficient
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hnR, one_mul,
    div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr)]
  dsimp only [firstScale]
  nlinarith

theorem ambient_quadratic_gap {n : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {L : ℝ≥0} (hL : ∀ r, |deriv ψ r| ≤ (L : ℝ)) (hn : 0 < n)
    {β c d b : ℝ} (hβ : 0 < β) (hc : 0 < c) (hd : 0 < d)
    {p z : Space (n + 1)}
    (hp : Cylinder.transverse n p ∈ closedBall 0 (2 * Real.sqrt n))
    (hz : Cylinder.transverse n z ∈ closedBall 0 (2 * Real.sqrt n))
    (hpc : cold ψ c d (Cylinder.transverse n p))
    (hne : parameter ψ β d b (Cylinder.transverse n z) ≠ b) :
    1 ≤ coefficient L c d / n * ‖z - p‖ ^ 2 := by
  have hh := quadratic_gap hψ hL hn hβ hc hd hp hz hpc hne
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (coefficient_nonneg _ _ _) (Nat.cast_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  rw [← map_sub]
  exact Cylinder.transverse_norm_le n (z - p)

end HotSpots.CoreCold
