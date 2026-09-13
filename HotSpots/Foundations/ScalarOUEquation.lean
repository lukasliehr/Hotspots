import HotSpots.Foundations.ScalarOUCoefficients
import HotSpots.Foundations.ScalarGaussianSpatialRegularity

/-! The actual scalar Gaussian OU integral, its initial value and classical evolution equation. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff
namespace HotSpots.ScalarOU
open ScalarGaussian

def value (f : ℝ → ℝ) (t x : ℝ) : ℝ := average f (decay t * x) (noise t)

@[simp] theorem value_zero (f : ℝ → ℝ) (x : ℝ) : value f 0 x = f x := by
  simp [value]

theorem value_continuous {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) : Continuous (fun q : ℝ × ℝ => value f q.1 q.2) := by
  unfold value
  exact (average_continuous hf hb).comp
    (((decay_continuous.comp continuous_fst).mul continuous_snd).prodMk
      (noise_continuous.comp continuous_fst))

theorem value_bound {f : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) (t x : ℝ) :
    |value f t x| ≤ C := average_bound hb _ _

variable {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
  {C D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
  (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
  (he : ∀ x, |deriv (deriv f) x| ≤ E)

include hf hD hE hb hd he in
theorem value_spatial_contDiff (t : ℝ) : ContDiff ℝ 2 (value f t) :=
  average_spatial_contDiff_two hf hD hE hb hd he (decay t) (noise t)

include hf hD hb hd in
theorem value_deriv (t : ℝ) : deriv (value f t) =
    fun x => decay t * value (deriv f) t x :=
  average_spatial_deriv (hf.of_le (by norm_num)) hD hb hd (decay t) (noise t)

include hf hD hE hb hd he in
theorem value_second_deriv (t : ℝ) : deriv (deriv (value f t)) =
    fun x => decay t ^ 2 * value (deriv (deriv f)) t x :=
  average_spatial_second_deriv hf hD hE hb hd he (decay t) (noise t)

include hf hD hE hb hd he in
theorem value_hasDerivAt_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => value f s x)
      (decay t ^ 2 * value (deriv (deriv f)) t x -
        x / 4 * (decay t * value (deriv f) t x)) t := by
  have hh := average_curve_second_derivative hf hD hE hb hd he
    ((decay_hasDerivAt t).mul_const x) (noise_hasDerivAt ht)
  have hnoise : noise t ≠ 0 := (noise_pos ht).ne'
  convert hh using 1
  · rfl
  · dsimp only [value]
    field_simp
    <;> ring

include hf hD hE hb hd he in
theorem value_equation {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => value f s x)
      (deriv (deriv (value f t)) x - x / 4 * deriv (value f t) x) t := by
  rw [value_second_deriv hf hD hE hb hd he t, value_deriv hf hD hb hd t]
  exact value_hasDerivAt_time hf hD hE hb hd he ht x

include hf hD hb hd in
theorem value_deriv_bound {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |deriv (value f t) x| ≤ D := by
  rw [value_deriv hf hD hb hd, abs_mul, abs_of_pos (decay_pos _)]
  exact (mul_le_mul (decay_le_one ht) (value_bound hd t x) (abs_nonneg _) (by norm_num)).trans_eq
    (one_mul D)

include hf hD hE hb hd he in
theorem value_second_deriv_bound {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |deriv (deriv (value f t)) x| ≤ E := by
  rw [value_second_deriv hf hD hE hb hd he, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hp : decay t ^ 2 ≤ 1 := pow_le_one₀ (decay_pos t).le (decay_le_one ht)
  exact (mul_le_mul hp (value_bound he t x) (abs_nonneg _) (by norm_num)).trans_eq (one_mul E)

end HotSpots.ScalarOU
