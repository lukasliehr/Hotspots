import HotSpots.Wings.Geometry.WingQuadraticBarrier
import HotSpots.Wings.Geometry.EvenConvexMonotone

/-! The actual maximum potential: core agreement, symmetry, and monotone wing fibers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped NNReal

namespace HotSpots.Wing

variable {n : ℕ}

def length (m : ℝ) : ℝ := Real.sqrt 2 * m

theorem length_pos {m : ℝ} (hm : 0 < m) : 0 < length m := mul_pos (by positivity) hm

def productPotential (E : ℝ × Space n → ℝ) (c m ell : ℝ) (p : ℝ × Space n) : ℝ :=
  max (E p) (productBarrier c m ell p)

theorem productPotential_even {E : ℝ × Space n → ℝ} (he : ∀ x y, E (-x, y) = E (x, y))
    (c m ell x : ℝ) (y : Space n) :
    productPotential E c m ell (-x, y) = productPotential E c m ell (x, y) := by
  simp only [productPotential, he, productBarrier_even]

theorem productPotential_core {E : ℝ × Space n → ℝ} (c m ell : ℝ) {x : ℝ}
    (hx : |x| ≤ 4) (y : Space n) (hE : 0 ≤ E (x, y)) :
    productPotential E c m ell (x, y) = E (x, y) := by
  rw [productPotential, productBarrier_core c m ell hx y, max_eq_left hE]

theorem quadratic_lower {ell r : ℝ} (hell : 0 ≤ ell) (hr : 0 < r) (hr1 : r ≤ 1) (z : ℝ) :
    ell * z ^ 2 / 2 ≤ ell * z ^ 2 / (2 * r) := by
  apply div_le_div_of_nonneg_left (mul_nonneg hell (sq_nonneg z)) (by positivity)
  linarith

theorem productPotential_lower {E : ℝ × Space n → ℝ} {c m ell : ℝ} (hell : 0 ≤ ell)
    {y : Space n} (hr : 0 < radial c m y) (hr1 : radial c m y ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    ell * z ^ 2 / 2 ≤ productPotential E c m ell (4 + z, y) := by
  exact (quadratic_lower hell hr hr1 z).trans
    ((productBarrier_right c m ell hz y).symm.le.trans (le_max_right _ _))

theorem productPotential_monotone {E : ℝ × Space n → ℝ}
    (hE : ConvexOn ℝ univ E) (he : ∀ x y, E (-x, y) = E (x, y))
    {c m ell : ℝ} (hell : 0 ≤ ell) (y : Space n) (hr : 0 < radial c m y) :
    MonotoneOn (fun z => productPotential E c m ell (4 + z, y)) (Ici 0) := by
  intro z hz w hw hzw
  change 0 ≤ z at hz
  change 0 ≤ w at hw
  apply max_le_max
  · exact even_fiber_monotone hE he y (by change 0 ≤ 4 + z; linarith)
      (by change 0 ≤ 4 + w; linarith) (by linarith)
  · rw [productBarrier_right c m ell hz y, productBarrier_right c m ell hw y]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hz hw).mpr hzw) hell) (by positivity)

end HotSpots.Wing
