import HotSpots.Wings.Geometry.WingPureThreshold
import HotSpots.Wings.Geometry.WingDomain

/-! The wing potential in the original Euclidean coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped NNReal

namespace HotSpots.Wing

variable {n : ℕ}

def potential (E : Space (n + 1) → ℝ) (c m ell : ℝ) (z : Space (n + 1)) : ℝ :=
  productPotential (fun p => E (Cylinder.point n p)) c m ell (Cylinder.coordinate n z)

theorem potential_formula (E : Space (n + 1) → ℝ) (c m ell : ℝ) (z : Space (n + 1)) :
    potential E c m ell z = max (E z)
      (ell * height (Cylinder.coordinate n z).1 ^ 2 / (2 * radial c m (Cylinder.coordinate n z).2)) := by
  simp only [potential, productPotential, productBarrier, QuadraticPerspective.value,
    Cylinder.point_coordinate, mul_div_assoc]

theorem potential_point (E : Space (n + 1) → ℝ) (c m ell : ℝ) (p : ℝ × Space n) :
    potential E c m ell (Cylinder.point n p) = productPotential (fun q => E (Cylinder.point n q)) c m ell p := by
  simp only [potential, Cylinder.coordinate_point]

theorem extension_product_even {E : Space (n + 1) → ℝ}
    (he : ∀ z, E (Cylinder.reflection n z) = E z) (x : ℝ) (y : Space n) :
    E (Cylinder.point n (-x, y)) = E (Cylinder.point n (x, y)) := by
  simpa only [Cylinder.reflection_point] using he (Cylinder.point n (x, y))

theorem potential_even {E : Space (n + 1) → ℝ}
    (he : ∀ z, E (Cylinder.reflection n z) = E z) (c m ell : ℝ) (z : Space (n + 1)) :
    potential E c m ell (Cylinder.reflection n z) = potential E c m ell z := by
  rw [Cylinder.reflection_apply, potential_point, productPotential_even (extension_product_even he)]
  rfl

theorem extension_product_convex {E : Space (n + 1) → ℝ} (hE : ConvexOn ℝ univ E) :
    ConvexOn ℝ univ (fun p : ℝ × Space n => E (Cylinder.point n p)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change E (Cylinder.point n (a • x + b • y)) ≤ _
  rw [map_add, map_smul, map_smul]
  exact hE.2 (mem_univ _) (mem_univ _) ha hb hab

variable {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)

include hc hm hM in
theorem potential_convex {E : Space (n + 1) → ℝ} (hE : ConvexOn ℝ univ E)
    {ell : ℝ} (hell : 0 ≤ ell) : ConvexOn ℝ (neighborhood n m) (potential E c m ell) := by
  have hp := productPotential_convex hc hm hM (extension_product_convex hE) hell (5 + length m)
  exact (hp.comp_linearMap (Cylinder.coordinate n).toLinearMap).subset
    (neighborhood_coordinates n m) (neighborhood_convex n m)

include hc hm hM in
theorem potential_lipschitzOn {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E) (ell : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (potential E c m ell) (neighborhood n m) := by
  have hp := hE.comp (Cylinder.point n).lipschitz
  obtain ⟨J, hJ⟩ := productPotential_lipschitzOn hc hm hM hp ell (5 + length m)
  exact ⟨J * ‖(Cylinder.coordinate n).toContinuousLinearMap‖₊,
    hJ.comp (Cylinder.coordinate n).lipschitz.lipschitzOnWith (neighborhood_coordinates n m)⟩

theorem potential_core {E : Space (n + 1) → ℝ} (c m ell : ℝ) {z : Space (n + 1)}
    (hz : z ∈ closure (CorePotential.core n)) (hE : 0 ≤ E z) : potential E c m ell z = E z := by
  have h := closure_slab_coordinates n (-4) 4 (2 * Real.sqrt n) hz
  have hx : |(Cylinder.coordinate n z).1| ≤ 4 := abs_le.mpr h.1
  have hp := productPotential_core (E := fun p => E (Cylinder.point n p))
    c m ell hx (Cylinder.coordinate n z).2
  simpa only [potential, Prod.mk.eta, Cylinder.point_coordinate] using
    hp (by simpa only [Prod.mk.eta, Cylinder.point_coordinate] using hE)

include hc hm hM in
theorem potential_pure_threshold {E : Space (n + 1) → ℝ} (hE : Continuous E)
    (he : ∀ z, E (Cylinder.reflection n z) = E z) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell : ℝ, 0 < ell → ∀ z ∈ Icc (C / Real.sqrt ell) (length m),
      ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        potential E c m ell (Cylinder.point n (4 + z, y)) = ell * z ^ 2 / (2 * radial c m y) ∧
        potential E c m ell (Cylinder.point n (-4 - z, y)) = ell * z ^ 2 / (2 * radial c m y) := by
  simpa only [potential_point, Function.comp_def] using pure_threshold (hE.comp (Cylinder.point n).continuous)
    (extension_product_even he) hc hm hM

include hc hm hM in
theorem potential_fiber_bounds {E : Space (n + 1) → ℝ} (hE : ConvexOn ℝ univ E)
    (he : ∀ z, E (Cylinder.reflection n z) = E z) {ell : ℝ} (hell : 0 ≤ ell)
    {y : Space n} (hy : y ∈ closedBall 0 (2 * Real.sqrt n)) :
    MonotoneOn (fun z => potential E c m ell (Cylinder.point n (4 + z, y))) (Ici 0) ∧
    ∀ z : ℝ, 0 ≤ z → ell * z ^ 2 / 2 ≤ potential E c m ell (Cylinder.point n (4 + z, y)) := by
  have hy2 := mem_closedBall_zero_iff.mp hy
  have hy3 : ‖y‖ ≤ 3 * Real.sqrt n := by linarith [Real.sqrt_nonneg (n : ℝ)]
  have hr := radial_bounds hc hm (hM y hy3)
  have hrpos : 0 < radial c m y := lt_of_lt_of_le (by norm_num) hr.1
  refine ⟨?_, ?_⟩
  · simpa only [potential_point] using productPotential_monotone (extension_product_convex hE)
      (extension_product_even he) hell y hrpos
  · intro z hz
    rw [potential_point]
    exact productPotential_lower hell hrpos hr.2 hz

end HotSpots.Wing
