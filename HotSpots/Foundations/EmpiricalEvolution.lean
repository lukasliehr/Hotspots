import HotSpots.Foundations.EmpiricalHessian
import HotSpots.Foundations.EmpiricalGradientBounds
import HotSpots.Foundations.AmbientRadialCalculus

/-! The empirical average's actual Laplacian and coordinatewise evolution equation. -/
noncomputable section
set_option autoImplicit false
open Set Filter Laplacian
open scoped Topology ContDiff BigOperators
namespace HotSpots.Empirical
variable {n : ℕ}

theorem average_bound {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, |f r| ≤ C)
    (y : Space n) : |average f y| ≤ C := by
  by_cases hn : n = 0
  · subst n
    simpa [average] using hC
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [average, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |f (y i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C := by gcongr with i; exact hb _
    _ = C := by simp [hn', mul_assoc]

theorem laplacian_average {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (y : Space n) :
    (Δ (average f)) y = average (deriv (deriv f)) y := by
  rw [Barrel.laplacian_eq_sum_gradient_differential (average_contDiff hf).contDiffAt]
  have hd := gradient_hasFDerivAt (hf.differentiable (by norm_num))
    (fun i : Fin n => (hf.differentiable_deriv_two (y i)).hasDerivAt)
  rw [hd.fderiv]
  simp [EuclideanSpace.inner_single_right, diagonal_apply, average, div_eq_mul_inv,
    Finset.sum_mul, Finset.mul_sum, mul_comm]

theorem average_coordinate_derivative {f : ℝ → ℝ} (hf : Differentiable ℝ f) (y : Space n) :
    average (fun r => r * deriv f r) y = inner ℝ y (gradient (average f) y) := by
  rw [gradient_average hf, EuclideanSpace.inner_eq_star_dotProduct]
  simp [WithLp.ofLp_toLp, dotProduct, average, div_eq_mul_inv,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem average_hasDerivAt {u v : ℝ → ℝ → ℝ} {t : ℝ} (y : Space n)
    (hu : ∀ r, HasDerivAt (fun s => u s r) (v t r) t) :
    HasDerivAt (fun s => average (u s) y) (average (v t) y) t := by
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hu (y i))).const_mul (n : ℝ)⁻¹

theorem average_ou_equation {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (u t))
    (ht : ∀ r, HasDerivAt (fun s => u s r)
      (deriv (deriv (u t)) r - r / 4 * deriv (u t) r) t) (y : Space n) :
    HasDerivAt (fun s => average (u s) y)
      ((Δ (average (u t))) y - inner ℝ y (gradient (average (u t)) y) / 4) t := by
  have hh := average_hasDerivAt (u := u)
    (v := fun s r => deriv (deriv (u s)) r - r / 4 * deriv (u s) r) (t := t) y ht
  have he : average (fun r => deriv (deriv (u t)) r - r / 4 * deriv (u t) r) y =
      (Δ (average (u t))) y - inner ℝ y (gradient (average (u t)) y) / 4 := by
    rw [laplacian_average hu, ← average_coordinate_derivative (hu.differentiable (by norm_num))]
    simp only [average, Finset.sum_sub_distrib]
    have hs : (∑ i : Fin n, y i / 4 * deriv (u t) (y i)) =
        (∑ i : Fin n, y i * deriv (u t) (y i)) / 4 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs]
    ring
  exact he ▸ hh

end HotSpots.Empirical
