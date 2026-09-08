import HotSpots.Foundations.HomogeneousGradient

/-! A Lipschitz function on the compact unit sphere has a globally Lipschitz
homogeneous extension, with an explicit bound through the origin. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.SphereAnalysis

variable {d : ℕ} {f : Space d → ℝ} {L M : ℝ≥0}

theorem norm_homogeneous_le (hM : ∀ x ∈ sphere (0 : Space d) 1, ‖f x‖ ≤ (M : ℝ)) (x : Space d) :
    ‖homogeneous f x‖ ≤ (M : ℝ) * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [homogeneous, norm_mul, Real.norm_eq_abs, abs_norm]
    calc
      ‖x‖ * ‖f (normalize x)‖ ≤ ‖x‖ * (M : ℝ) := by
        gcongr
        exact hM _ (normalize_mem_sphere hx)
      _ = _ := mul_comm _ _

theorem homogeneous_lipschitz_bound (hL : LipschitzOnWith L f (sphere (0 : Space d) 1))
    (hM : ∀ x ∈ sphere (0 : Space d) 1, ‖f x‖ ≤ (M : ℝ)) :
    LipschitzWith (M + 2 * L) (homogeneous f) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  change ‖homogeneous f x - homogeneous f y‖ ≤ ((M : ℝ) + 2 * (L : ℝ)) * ‖x - y‖
  have hC : (M : ℝ) ≤ (M : ℝ) + 2 * (L : ℝ) := by linarith [L.coe_nonneg]
  by_cases hx : x = 0
  · subst x
    simpa using (norm_homogeneous_le hM y).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg y))
  by_cases hy : y = 0
  · subst y
    simpa using (norm_homogeneous_le hM x).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg x))
  have hD : ‖f (normalize x) - f (normalize y)‖ ≤ (L : ℝ) * ‖normalize x - normalize y‖ := by
    have h := hL.dist_le_mul (normalize x) (normalize_mem_sphere hx) (normalize y) (normalize_mem_sphere hy)
    simpa only [dist_eq_norm] using h
  calc
    _ = ‖‖x‖ * (f (normalize x) - f (normalize y)) + (‖x‖ - ‖y‖) * f (normalize y)‖ := by
      unfold homogeneous
      congr 1
      ring
    _ ≤ ‖‖x‖ * (f (normalize x) - f (normalize y))‖ + ‖(‖x‖ - ‖y‖) * f (normalize y)‖ :=
      norm_add_le _ _
    _ = ‖x‖ * ‖f (normalize x) - f (normalize y)‖ + |‖x‖ - ‖y‖| * ‖f (normalize y)‖ := by
      simp only [norm_mul, Real.norm_eq_abs, abs_norm]
    _ ≤ ‖x‖ * ((L : ℝ) * ‖normalize x - normalize y‖) + |‖x‖ - ‖y‖| * (M : ℝ) := by
      gcongr
      exact hM _ (normalize_mem_sphere hy)
    _ = (L : ℝ) * (‖x‖ * ‖normalize x - normalize y‖) + (M : ℝ) * |‖x‖ - ‖y‖| := by ring
    _ ≤ (L : ℝ) * (2 * ‖x - y‖) + (M : ℝ) * ‖x - y‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (normalize_scaled_distance x hy) L.coe_nonneg)
        (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) M.coe_nonneg)
    _ = _ := by ring

theorem homogeneous_lipschitz (hL : LipschitzOnWith L f (sphere (0 : Space d) 1)) :
    ∃ C : ℝ≥0, LipschitzWith C (homogeneous f) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Space d) 1).exists_bound_of_continuousOn hL.continuousOn
  let M' : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨M' + 2 * L, homogeneous_lipschitz_bound hL (M := M') ?_⟩
  intro x hx
  exact (hM x hx).trans (le_max_left M 0)

end HotSpots.SphereAnalysis
