import HotSpots.Foundations.ScalarClipping

/-! Euclidean clipping and its exact effect on the empirical excess.
Blueprint: `lem:vector`.
-/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped BigOperators

namespace HotSpots.Clipping

variable {n : ℕ}

def vector (a : ℝ) (y : Space n) : Space n := WithLp.toLp 2 (fun i => scalar a (y i))

@[simp] theorem vector_apply (a : ℝ) (y : Space n) (i : Fin n) : vector a y i = scalar a (y i) := rfl

theorem norm_le_of_abs_apply_le {x y : Space n} (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  exact sq_le_sq.mpr (h i)

theorem norm_sub_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (y z : Space n) :
    ‖vector a y - vector a z‖ ≤ ‖y - z‖ := by
  apply norm_le_of_abs_apply_le
  intro i
  exact abs_sub_le ha (y i) (z i)

theorem vector_lipschitz {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    LipschitzWith 1 (vector (n := n) a) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using norm_sub_le ha y z

theorem norm_bounds {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (y : Space n) :
    a * ‖y‖ ≤ ‖vector a y‖ ∧ ‖vector a y‖ ≤ ‖y‖ := by
  constructor
  · have h : ‖a • y‖ ≤ ‖vector a y‖ := by
      apply norm_le_of_abs_apply_le
      intro i
      change |a * y i| ≤ |scalar a (y i)|
      simpa only [abs_mul, abs_of_nonneg ha.1] using
        (abs_bounds ha (y i)).1
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1] using h
  · exact norm_le_of_abs_apply_le (fun i => (abs_bounds ha (y i)).2)

theorem preserves_closedBall {a R : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    MapsTo (vector (n := n) a) (closedBall 0 R) (closedBall 0 R) := by
  intro y hy
  rw [mem_closedBall_zero_iff] at hy ⊢
  exact (norm_bounds ha y).2.trans hy

theorem excess_nonneg (r : ℝ) : 0 ≤ excess r := sq_nonneg _

theorem excess_le_sq (r : ℝ) : excess r ≤ r ^ 2 := by
  have h : max (|r| - 1) 0 ≤ |r| := max_le (by linarith) (abs_nonneg r)
  have hs := (sq_le_sq₀ (le_max_right _ _) (abs_nonneg r)).mpr h
  simpa only [excess, sq_abs] using hs

def excessAverage (y : Space n) : ℝ := (∑ i : Fin n, excess (y i)) / n

theorem excessAverage_nonneg (y : Space n) : 0 ≤ excessAverage y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => excess_nonneg _) (Nat.cast_nonneg _)

theorem excessAverage_vector {a : ℝ} (ha : 0 ≤ a) (y : Space n) :
    excessAverage (vector a y) = a ^ 2 * excessAverage y := by
  simp only [excessAverage, vector_apply, excess_scalar ha]
  rw [← Finset.mul_sum]
  ring

theorem excessAverage_le (y : Space n) : excessAverage y ≤ ‖y‖ ^ 2 / n := by
  unfold excessAverage
  rw [EuclideanSpace.real_norm_sq_eq]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => excess_le_sq (y i))
    (Nat.cast_nonneg _)

theorem terminal_excess_bound {a d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {y : Space n} (hy : ‖y‖ ^ 2 / n ≤ 4) (hd : 4 * a ^ 2 < d / 3) :
    excessAverage (vector a y) < d / 3 := by
  rw [excessAverage_vector ha.1]
  have h := mul_le_mul_of_nonneg_left ((excessAverage_le y).trans hy) (sq_nonneg a)
  nlinarith

end HotSpots.Clipping
