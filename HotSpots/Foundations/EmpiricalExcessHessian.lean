import HotSpots.Foundations.EmpiricalGradientBounds
import HotSpots.Foundations.EmpiricalHessian
import HotSpots.Foundations.EuclideanGrid

/-! The square and excess statistics satisfy the exact Hessian bounds;
the excess statement excludes precisely the coordinate break hyperplanes.
Blueprint: `lem:hcalc`.
-/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ContDiff

namespace HotSpots.Clipping

def excessSecond (r : ℝ) : ℝ := if r < -1 ∨ 1 < r then 2 else 0

theorem excessSecond_bound (r : ℝ) : |excessSecond r| ≤ 2 := by
  unfold excessSecond
  split_ifs <;> norm_num

theorem excess_second_hasDerivAt {x : ℝ} (hm : x ≠ -1) (hp : x ≠ 1) :
    HasDerivAt (deriv excess) (excessSecond x) x := by
  by_cases hl : x < -1
  · simpa only [excessSecond, hl, true_or, ↓reduceIte] using excess_second_left hl
  · by_cases hr : 1 < x
    · simpa only [excessSecond, hr, or_true, ↓reduceIte] using excess_second_right hr
    · have hx : x ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hm), lt_of_le_of_ne (le_of_not_gt hr) hp⟩
      simpa only [excessSecond, hl, hr, or_self, ↓reduceIte] using excess_second_middle hx

end HotSpots.Clipping

namespace HotSpots.Empirical

variable {n : ℕ}

theorem square_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
  simpa using (hasDerivAt_id r).fun_pow 2

theorem square_second_hasDerivAt (r : ℝ) :
    HasDerivAt (deriv (fun x : ℝ => x ^ 2)) 2 r := by
  have he : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := funext fun x => (square_hasDerivAt x).deriv
  rw [he]
  simpa using (hasDerivAt_id r).const_mul 2

theorem square_hessian_bound (y : Space n) :
    ‖fderiv ℝ (gradient (average (fun r : ℝ => r ^ 2))) y‖ ≤ 2 / n :=
  hessian_bound (fun r => (square_hasDerivAt r).differentiableAt)
    (fun i => square_second_hasDerivAt (y i)) (by norm_num) (fun _ => by norm_num)

theorem excess_hasHessian {y : Space n} (hy : ∀ i, y i ≠ -1 ∧ y i ≠ 1) :
    HasFDerivAt (gradient (average Clipping.excess))
      (diagonal (fun i => Clipping.excessSecond (y i) / n)) y :=
  gradient_hasFDerivAt (fun r => (Clipping.excess_hasDerivAt r).differentiableAt)
    (fun i => Clipping.excess_second_hasDerivAt (hy i).1 (hy i).2)

theorem excess_hessian_bound {y : Space n} (hy : ∀ i, y i ≠ -1 ∧ y i ≠ 1) :
    ‖fderiv ℝ (gradient (average Clipping.excess)) y‖ ≤ 2 / n :=
  hessian_bound (fun r => (Clipping.excess_hasDerivAt r).differentiableAt)
    (fun i => Clipping.excess_second_hasDerivAt (hy i).1 (hy i).2) (by norm_num)
    (fun i => Clipping.excessSecond_bound (y i))

theorem ae_away_breaks : ∀ᵐ y : Space n ∂volume, ∀ i, y i ≠ -1 ∧ y i ≠ 1 :=
  ae_all_iff.mpr fun i => (Grid.coordinate_ae_ne i (-1)).and (Grid.coordinate_ae_ne i 1)

theorem excess_ae_hessian_bound : ∀ᵐ y : Space n ∂volume,
    DifferentiableAt ℝ (gradient (average Clipping.excess)) y ∧
      ‖fderiv ℝ (gradient (average Clipping.excess)) y‖ ≤ 2 / n := by
  filter_upwards [ae_away_breaks] with y hy
  exact ⟨(excess_hasHessian hy).differentiableAt, excess_hessian_bound hy⟩

end HotSpots.Empirical
