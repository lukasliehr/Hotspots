import HotSpots.Wings.Geometry.CoreConvexExtension

/-! The actual excess sum and concave squared radius used in the wings. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped BigOperators ContDiff

namespace HotSpots.Wing

variable {n : ℕ}

def excessSum (c : ℝ) (y : Space n) : ℝ := c * ∑ i : Fin n, Clipping.excess (y i)

theorem excessSum_nonneg {c : ℝ} (hc : 0 ≤ c) (y : Space n) : 0 ≤ excessSum c y :=
  mul_nonneg hc (Finset.sum_nonneg fun _ _ => Clipping.excess_nonneg _)

theorem excessSum_le_norm_sq {c : ℝ} (hc : 0 ≤ c) (y : Space n) : excessSum c y ≤ c * ‖y‖ ^ 2 := by
  unfold excessSum
  rw [EuclideanSpace.real_norm_sq_eq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Clipping.excess_le_sq (y i)) hc

theorem excessSum_contDiff (c : ℝ) : ContDiff ℝ 1 (excessSum (n := n) c) := by
  have h := Clipping.excess_contDiff
  unfold excessSum
  fun_prop

theorem excessSum_convex {c : ℝ} (hc : 0 ≤ c) : ConvexOn ℝ univ (excessSum (n := n) c) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb hab
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    Clipping.excess_convex.2 (mem_univ (y i)) (mem_univ (z i)) ha hb hab)
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  change c * (∑ i : Fin n, Clipping.excess (a * y i + b * z i)) ≤ _
  calc
    _ ≤ c * (a * ∑ i : Fin n, Clipping.excess (y i) + b * ∑ i : Fin n, Clipping.excess (z i)) :=
      mul_le_mul_of_nonneg_left hs hc
    _ = _ := by simp only [excessSum, smul_eq_mul]; ring

def radial (c m : ℝ) (y : Space n) : ℝ := 1 - (2 / m ^ 2) * excessSum c y

theorem radial_contDiff (c m : ℝ) : ContDiff ℝ 1 (radial (n := n) c m) :=
  contDiff_const.sub (contDiff_const.mul (excessSum_contDiff c))

theorem radial_concave {c : ℝ} (hc : 0 ≤ c) (m : ℝ) : ConcaveOn ℝ univ (radial (n := n) c m) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb hab
  have h := mul_le_mul_of_nonneg_left ((excessSum_convex (n := n) hc).2 (mem_univ y) (mem_univ z) ha hb hab)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg m))
  simp only [smul_eq_mul, radial] at h ⊢
  nlinarith

theorem radial_bounds {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m) {y : Space n}
    (hy : 4 * excessSum c y ≤ m ^ 2) : radial c m y ∈ Icc (1 / 2 : ℝ) 1 := by
  have hpos : 0 < m ^ 2 := sq_pos_of_pos hm
  have hmul : 4 * excessSum c y / m ^ 2 ≤ 1 :=
    (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hy)
  have hn := excessSum_nonneg hc y
  have hi := inv_pos.mpr hpos
  simp only [radial, mem_Icc, div_eq_mul_inv] at *
  constructor <;> nlinarith [mul_nonneg hn hi.le]

theorem exists_length {c : ℝ} (hc : 0 ≤ c) :
    ∃ m : ℝ, 0 < m ∧ ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2 := by
  let m := 6 * Real.sqrt (c * n) + 1
  have hs := Real.sq_sqrt (mul_nonneg hc (Nat.cast_nonneg n))
  refine ⟨m, by dsimp [m]; positivity, ?_⟩
  intro y hy
  have hy2 := (sq_le_sq₀ (norm_nonneg y) (by positivity : 0 ≤ 3 * Real.sqrt n)).mpr hy
  have hsN := Real.sq_sqrt (Nat.cast_nonneg n)
  have hg := excessSum_le_norm_sq hc y
  have hm := mul_le_mul_of_nonneg_left hy2 hc
  dsimp [m]
  nlinarith [Real.sqrt_nonneg (c * n)]

end HotSpots.Wing
