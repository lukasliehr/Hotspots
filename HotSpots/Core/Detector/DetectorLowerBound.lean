import HotSpots.Core.Detector.DetectorIntegral

/-! Quantitative positivity of the clipped detector for densities with uniform local bounds. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Detector

theorem clipped_bracket_lower {p : ℝ → ℝ} {c L a astar α u : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hstar : 0 < astar)
    (hα : α ∈ Icc astar (3 / 4)) (hu : u ∈ Icc 0 a)
    (hp : c ≤ p 1) (hd : ∀ x y, |p x - p y| ≤ L * |x - y|)
    (hsmall : L * a * (1 + (astar⁻¹) ^ 2) ≤ c / 6) :
    c / 6 ≤ α⁻¹ * p (1 + u / α) - p (1 - u) := by
  have hαpos : 0 < α := hstar.trans_le hα.1
  have hqpos : 0 ≤ α⁻¹ := inv_nonneg.mpr hαpos.le
  have hqlo : (4 / 3 : ℝ) ≤ α⁻¹ := by
    simpa using (inv_anti₀ hαpos hα.2)
  have hqhi : α⁻¹ ≤ astar⁻¹ := inv_anti₀ hstar hα.1
  have hsq : (α⁻¹) ^ 2 ≤ (astar⁻¹) ^ 2 := by
    nlinarith [inv_nonneg.mpr hstar.le]
  have ho : p 1 - L * u * α⁻¹ ≤ p (1 + u / α) := by
    have h := (abs_le.mp (hd (1 + u / α) 1)).1
    rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg hu.1 hαpos.le)] at h
    rw [div_eq_mul_inv] at h ⊢
    nlinarith
  have hi : p (1 - u) ≤ p 1 + L * u := by
    have h := (abs_le.mp (hd (1 - u) 1)).2
    have he : 1 - u - 1 = -u := by ring
    rw [he, abs_neg, abs_of_nonneg hu.1] at h
    linarith
  have hcost : L * u * (1 + (α⁻¹) ^ 2) ≤ L * a * (1 + (astar⁻¹) ^ 2) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hu.2 hL
    · linarith
    · positivity
    · exact mul_nonneg hL (hu.1.trans hu.2)
  calc
    _ ≤ c / 3 - L * a * (1 + (astar⁻¹) ^ 2) := by linarith
    _ ≤ (α⁻¹ - 1) * c - L * u * (1 + (α⁻¹) ^ 2) := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (1 / 3 : ℝ) ≤ α⁻¹ - 1) hc
      nlinarith
    _ ≤ (α⁻¹ - 1) * p 1 - L * u * (1 + (α⁻¹) ^ 2) := by
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hp (by linarith)) _
    _ = α⁻¹ * (p 1 - L * u * α⁻¹) - (p 1 + L * u) := by ring
    _ ≤ α⁻¹ * p (1 + u / α) - p (1 - u) :=
      sub_le_sub (mul_le_mul_of_nonneg_left ho hqpos) hi

theorem clipped_expectation_positive {p : ℝ → ℝ} {c L a astar α : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 < a) (ha₁ : a < 1 / 2)
    (hstar : 0 < astar) (hα : α ∈ Icc astar (3 / 4))
    (hpcont : Continuous p) (hp : c ≤ p 1)
    (hd : ∀ x y, |p x - p y| ≤ L * |x - y|)
    (hsmall : L * a * (1 + (astar⁻¹) ^ 2) ≤ c / 6) :
    c / 6 ≤ ∫ r, antisymmetric (omega a ha) (Clipping.scalar α r) * p r := by
  rw [clipped_integral (omega_contDiff a ha).continuous (omega_compactSupport a ha)
    hpcont (omega_tsupport_open a ha) ha₁ (hstar.trans_le hα.1)]
  calc
    _ = ∫ u, omega a ha u * (c / 6) := by rw [integral_mul_const, omega_integral, one_mul]
    _ ≤ _ := by
      apply integral_mono
      · exact (omega_integrable a ha).mul_const _
      · exact weighted_integrable (omega_contDiff a ha).continuous
          (omega_compactSupport a ha) (by fun_prop)
      · intro u
        by_cases hz : omega a ha u = 0
        · simp [hz]
        · have hu := omega_tsupport_open a ha (subset_tsupport _ hz)
          exact mul_le_mul_of_nonneg_left
            (clipped_bracket_lower hc hL hstar hα ⟨hu.1.le, hu.2.le⟩ hp hd hsmall)
            (omega_nonneg a ha u)

def radius (c L astar : ℝ) : ℝ := min (1 / 4) (c / (12 * L * (1 + (astar⁻¹) ^ 2)))

theorem radius_conditions {c L astar : ℝ} (hc : 0 < c) (hL : 0 < L) :
    0 < radius c L astar ∧ radius c L astar < 1 / 2 ∧
      L * radius c L astar * (1 + (astar⁻¹) ^ 2) ≤ c / 6 := by
  have hp : 0 < 12 * L * (1 + (astar⁻¹) ^ 2) := by positivity
  refine ⟨lt_min (by norm_num) (div_pos hc hp), ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · have h := (le_div_iff₀ hp).mp (min_le_right (1 / 4 : ℝ)
      (c / (12 * L * (1 + (astar⁻¹) ^ 2))))
    unfold radius
    nlinarith

end HotSpots.Detector
