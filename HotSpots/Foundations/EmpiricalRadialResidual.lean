import HotSpots.Foundations.EmpiricalOU
import HotSpots.Foundations.RadialResidualArithmetic

/-! The actual empirical OU field has an O((1+radial deficit)/n) spherical residual. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Laplacian
open scoped Topology ContDiff NNReal
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

theorem unit_inner_bound (u : Polar.UnitSphere n) (v : Space n) : |inner ℝ (u : Space n) v| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs, sphere_norm, one_mul] using
    (norm_inner_le_norm (𝕜 := ℝ) (u : Space n) v)

theorem unit_hessian_bound (u : Polar.UnitSphere n) (H : Space n →L[ℝ] Space n) :
    |inner ℝ (u : Space n) (H u)| ≤ ‖H‖ := by
  apply (unit_inner_bound u (H u)).trans
  simpa only [sphere_norm, mul_one] using H.le_opNorm (u : Space n)

theorem empirical_pullback_residual {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
    (he : ∀ x, |deriv (deriv f) x| ≤ E)
    (hn : 0 < n) {t r : ℝ} (ht : 0 < t)
    (hrlow : (2 * Real.sqrt n) / 4 ≤ r) (hrup : r ≤ 2 * Real.sqrt n)
    (u : Polar.UnitSphere n) :
    |deriv (fun s => EmpiricalOU.value f s ((2 * Real.sqrt n) • (u : Space n))) t -
      (Δ (pullback (2 * Real.sqrt n) (EmpiricalOU.value f t))) (r • (u : Space n))| ≤
      (20 * E + 10 * D) * (1 + (2 * Real.sqrt n) ^ 2 - r ^ 2) / n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  let R := 2 * Real.sqrt (n : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := lt_of_lt_of_le (by dsimp [R]; positivity : 0 < R / 4) hrlow
  have hRn : R ^ 2 = 4 * (n : ℝ) := by dsimp [R]; rw [mul_pow, Real.sq_sqrt hn'.le]; ring
  have hF := EmpiricalOU.spatial_contDiff (n := n) hf hC hD hE hb hd he t
  rw [(EmpiricalOU.equation hf hC hD hE hb hd he ht _).deriv,
    pullback_residual_formula hF hR hr hRn u]
  have hv : |inner ℝ (u : Space n) (gradient (EmpiricalOU.value f t) (R • (u : Space n)))| ≤
      (2 * D) / R := by
    calc
      _ ≤ ‖gradient (EmpiricalOU.value f t) (R • (u : Space n))‖ := unit_inner_bound u _
      _ ≤ D / Real.sqrt n := EmpiricalOU.gradient_bound hf hC hD hE hb hd he hn ht.le _
      _ = _ := by dsimp [R]; ring
  have hh : |inner ℝ (u : Space n)
      (fderiv ℝ (gradient (EmpiricalOU.value f t)) (R • (u : Space n)) u)| ≤ (4 * E) / R ^ 2 := by
    calc
      _ ≤ ‖fderiv ℝ (gradient (EmpiricalOU.value f t)) (R • (u : Space n))‖ := unit_hessian_bound u _
      _ ≤ E / n := EmpiricalOU.hessian_bound hf hC hD hE hb hd he ht.le _
      _ = _ := by rw [hRn]; ring
  have hh' := residual_numeric_bound hn hR hr hRn hrlow hrup hE
    (mul_nonneg (by norm_num) hD) (mul_nonneg (by norm_num) hE)
    (EmpiricalOU.laplacian_bound hf hC hD hE hb hd he ht.le (R • (u : Space n))) hv hh
  have hk : 4 * E + 5 * (2 * D) + 4 * (4 * E) = 20 * E + 10 * D := by ring
  rw [hk] at hh'
  exact hh'

end HotSpots.RadialProjection
