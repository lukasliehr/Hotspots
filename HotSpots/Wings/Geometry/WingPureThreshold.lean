import HotSpots.Wings.Geometry.WingProductRegularity

/-! A single threshold constant, independent of stiffness, gives the exact pure wings. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric

namespace HotSpots.Wing

variable {n : ℕ}

theorem pure_right_of_bound {E : ℝ × Space n → ℝ} {c m ell M C z : ℝ} {y : Space n}
    (hell : 0 < ell) (hC : 0 < C) (hCM : M < C ^ 2 / 2) (hE : E (4 + z, y) ≤ M)
    (hz : C / Real.sqrt ell ≤ z) (hr : 0 < radial c m y) (hr1 : radial c m y ≤ 1) :
    productPotential E c m ell (4 + z, y) = ell * z ^ 2 / (2 * radial c m y) := by
  have hs : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
  have hzpos : 0 < z := (div_pos hC hs).trans_le hz
  have hCz : C ≤ z * Real.sqrt ell := (div_le_iff₀ hs).mp hz
  have hsq := (sq_le_sq₀ hC.le (mul_nonneg hzpos.le hs.le)).mpr hCz
  rw [mul_pow, Real.sq_sqrt hell.le] at hsq
  have hsmall : E (4 + z, y) ≤ ell * z ^ 2 / 2 := by nlinarith
  rw [productPotential, productBarrier_right c m ell hzpos.le y,
    max_eq_right (hsmall.trans (quadratic_lower hell.le hr hr1 z))]

theorem pure_threshold {E : ℝ × Space n → ℝ} (hE : Continuous E)
    (he : ∀ x y, E (-x, y) = E (x, y)) {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell : ℝ, 0 < ell → ∀ z ∈ Icc (C / Real.sqrt ell) (length m),
      ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        productPotential E c m ell (4 + z, y) = ell * z ^ 2 / (2 * radial c m y) ∧
        productPotential E c m ell (-4 - z, y) = ell * z ^ 2 / (2 * radial c m y) := by
  obtain ⟨M, hMbound⟩ := ((compactProduct_compact n (4 + length m)).image hE).isBounded.exists_norm_le
  let C := 2 * (|M| + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCM : M < C ^ 2 / 2 := by dsimp [C]; nlinarith [abs_nonneg M, le_abs_self M, sq_nonneg |M|]
  refine ⟨C, hC, ?_⟩
  intro ell hell z hz y hy
  have hzpos : 0 < z := (div_pos hC (Real.sqrt_pos.mpr hell)).trans_le hz.1
  have hy2 := mem_closedBall_zero_iff.mp hy
  have hy3 : ‖y‖ ≤ 3 * Real.sqrt n := by linarith [Real.sqrt_nonneg (n : ℝ)]
  have hp : (4 + z, y) ∈ compactProduct n (4 + length m) := by
    refine ⟨⟨?_, ?_⟩, mem_closedBall_zero_iff.mpr hy3⟩
    · linarith [length_pos hm]
    · linarith [hz.2]
  have hbound : E (4 + z, y) ≤ M :=
    (le_abs_self _).trans (hMbound _ ⟨(4 + z, y), hp, rfl⟩)
  have hr := radial_bounds hc hm (hM y hy3)
  have hright := pure_right_of_bound hell hC hCM hbound hz.1 (lt_of_lt_of_le (by norm_num) hr.1) hr.2
  refine ⟨hright, ?_⟩
  rw [show -4 - z = -(4 + z) by ring, productPotential_even he, hright]

end HotSpots.Wing
