import HotSpots.Wings.Geometry.WingAxialHeight

/-! Convexity and C1 regularity of the actual quadratic wing barrier. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped ContDiff NNReal

namespace HotSpots.Wing

variable {n : ℕ}

def productBarrier (c m ell : ℝ) (p : ℝ × Space n) : ℝ :=
  ell * QuadraticPerspective.value (height p.1) (radial c m p.2)

def compactProduct (n : ℕ) (T : ℝ) : Set (ℝ × Space n) :=
  Icc (-T) T ×ˢ closedBall 0 (3 * Real.sqrt n)

theorem compactProduct_compact (n : ℕ) (T : ℝ) : IsCompact (compactProduct n T) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem compactProduct_convex (n : ℕ) (T : ℝ) : Convex ℝ (compactProduct n T) :=
  (convex_Icc _ _).prod (convex_closedBall _ _)

variable {c m ell : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)

include hc hm hM in
theorem productBarrier_contDiffOn (ell T : ℝ) : ContDiffOn ℝ 1 (productBarrier c m ell) (compactProduct n T) := by
  have hh : ContDiff ℝ 1 (fun p : ℝ × Space n => height p.1 ^ 2) := height_sq_contDiff.comp contDiff_fst
  have hr : ContDiff ℝ 1 (fun p : ℝ × Space n => radial c m p.2) := (radial_contDiff c m).comp contDiff_snd
  unfold productBarrier QuadraticPerspective.value
  apply contDiffOn_const.mul (hh.contDiffOn.div (contDiffOn_const.mul hr.contDiffOn) ?_)
  intro p hp
  have hy := mem_closedBall_zero_iff.mp hp.2
  have hb := (radial_bounds hc hm (hM p.2 hy)).1
  have hrpos : 0 < radial c m p.2 := lt_of_lt_of_le (by norm_num) hb
  positivity

include hc hm hM in
theorem productBarrier_lipschitzOn (ell T : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (productBarrier c m ell) (compactProduct n T) :=
  (productBarrier_contDiffOn hc hm hM ell T).exists_lipschitzOnWith one_ne_zero
    (compactProduct_convex n T) (compactProduct_compact n T)

include hc hm hM in
theorem productBarrier_convex (hell : 0 ≤ ell) (T : ℝ) :
    ConvexOn ℝ (compactProduct n T) (productBarrier c m ell) := by
  have hh : ConvexOn ℝ univ (fun p : ℝ × Space n => height p.1) := by
    simpa only [preimage_univ, Function.comp_def, LinearMap.fst_apply] using
      height_convex.comp_linearMap (LinearMap.fst ℝ ℝ (Space n))
  have hr : ConcaveOn ℝ univ (fun p : ℝ × Space n => radial c m p.2) := by
    simpa only [preimage_univ, Function.comp_def, LinearMap.snd_apply] using
      (radial_concave (n := n) hc m).comp_linearMap (LinearMap.snd ℝ ℝ (Space n))
  have hq := QuadraticPerspective.convex
    (hh.subset (subset_univ _) (compactProduct_convex n T))
    (hr.subset (subset_univ _) (compactProduct_convex n T))
    (fun p _ => height_nonneg p.1)
    (fun p hp => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (radial_bounds hc hm (hM p.2 (mem_closedBall_zero_iff.mp hp.2))).1)
  exact ConvexOn.smul hell hq

theorem productBarrier_even (c m ell x : ℝ) (y : Space n) :
    productBarrier c m ell (-x, y) = productBarrier c m ell (x, y) := by
  simp only [productBarrier, height_neg]

theorem productBarrier_core (c m ell : ℝ) {x : ℝ} (hx : |x| ≤ 4) (y : Space n) :
    productBarrier c m ell (x, y) = 0 := by
  simp only [productBarrier, height_zero hx, QuadraticPerspective.value, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero]

theorem productBarrier_right (c m ell : ℝ) {z : ℝ} (hz : 0 ≤ z) (y : Space n) :
    productBarrier c m ell (4 + z, y) = ell * z ^ 2 / (2 * radial c m y) := by
  simp only [productBarrier, height_right hz, QuadraticPerspective.value, mul_div_assoc]

end HotSpots.Wing
