import HotSpots.Foundations.ScalarOUEquation
import HotSpots.Foundations.EmpiricalEvolution

/-! The empirical Gaussian OU field, with dimension-sharp derivative bounds. -/
noncomputable section
set_option autoImplicit false
open Set Filter Laplacian
open scoped Topology ContDiff BigOperators NNReal
namespace HotSpots.EmpiricalOU
variable {n : ℕ}

def value (f : ℝ → ℝ) (t : ℝ) (y : Space n) : ℝ := Empirical.average (ScalarOU.value f t) y

@[simp] theorem value_zero (f : ℝ → ℝ) (y : Space n) : value f 0 y = Empirical.average f y := by
  simp only [value, Empirical.average, ScalarOU.value_zero]

variable {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
  {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
  (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
  (he : ∀ x, |deriv (deriv f) x| ≤ E)
include hf hC hD hE hb hd he

theorem spatial_contDiff (t : ℝ) : ContDiff ℝ 2 (value (n := n) f t) :=
  Empirical.average_contDiff (ScalarOU.value_spatial_contDiff hf hD hE hb hd he t)

theorem equation {t : ℝ} (ht : 0 < t) (y : Space n) :
    HasDerivAt (fun s => value f s y)
      ((Δ (value f t)) y - inner ℝ y (gradient (value f t) y) / 4) t :=
  Empirical.average_ou_equation (ScalarOU.value_spatial_contDiff hf hD hE hb hd he t)
    (ScalarOU.value_equation hf hD hE hb hd he ht) y

theorem value_bound (t : ℝ) (y : Space n) : |value f t y| ≤ C :=
  Empirical.average_bound hC (ScalarOU.value_bound hb t) y

theorem gradient_bound (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (y : Space n) :
    ‖gradient (value f t) y‖ ≤ D / Real.sqrt n :=
  Empirical.gradient_bound hn
    (fun i => (ScalarOU.value_spatial_contDiff hf hD hE hb hd he t).differentiable (by norm_num) (y i))
    hD (fun i => ScalarOU.value_deriv_bound hf hD hb hd ht (y i))

theorem hessian_bound {t : ℝ} (ht : 0 ≤ t) (y : Space n) :
    ‖fderiv ℝ (gradient (value f t)) y‖ ≤ E / n :=
  Empirical.smooth_hessian_bound (ScalarOU.value_spatial_contDiff hf hD hE hb hd he t)
    hE (ScalarOU.value_second_deriv_bound hf hD hE hb hd he ht) y

theorem laplacian_bound {t : ℝ} (ht : 0 ≤ t) (y : Space n) : |(Δ (value f t)) y| ≤ E := by
  change |(Δ (Empirical.average (ScalarOU.value f t))) y| ≤ E
  rw [Empirical.laplacian_average (ScalarOU.value_spatial_contDiff hf hD hE hb hd he t)]
  exact Empirical.average_bound hE (ScalarOU.value_second_deriv_bound hf hD hE hb hd he ht) y

theorem continuous : Continuous (fun q : ℝ × Space n => value f q.1 q.2) := by
  unfold value Empirical.average
  apply continuous_const.mul
  apply continuous_finset_sum
  intro i _
  exact (ScalarOU.value_continuous hf.continuous hb).comp
    (continuous_fst.prodMk ((Empirical.coordinate i).continuous.comp continuous_snd))

theorem lipschitz (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith ⟨D / Real.sqrt n, div_nonneg hD (Real.sqrt_nonneg _)⟩ (value (n := n) f t) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    ((spatial_contDiff hf hC hD hE hb hd he t).differentiable (by norm_num))
  intro y
  have heq : ‖gradient (value f t) y‖ = ‖fderiv ℝ (value f t) y‖ :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.norm_map _
  exact_mod_cast heq ▸ gradient_bound hf hC hD hE hb hd he hn ht y

theorem time_derivative_bound (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (y : Space n) (hy : ‖y‖ ≤ 2 * Real.sqrt n) :
    |deriv (fun s => value f s y) t| ≤ E + D / 2 := by
  rw [(equation hf hC hD hE hb hd he ht y).deriv]
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hgrad := gradient_bound hf hC hD hE hb hd he hn ht.le y
  have hi : |inner ℝ y (gradient (value f t) y)| ≤ 2 * D := by
    calc
      _ ≤ ‖y‖ * ‖gradient (value f t) y‖ := by simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) y (gradient (value f t) y))
      _ ≤ (2 * Real.sqrt n) * (D / Real.sqrt n) :=
        mul_le_mul hy hgrad (norm_nonneg _) (by positivity)
      _ = 2 * D := by field_simp
  calc
    _ ≤ |(Δ (value f t)) y| + |inner ℝ y (gradient (value f t) y) / 4| := abs_sub _ _
    _ ≤ E + D / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [laplacian_bound hf hC hD hE hb hd he ht.le y]

end HotSpots.EmpiricalOU
