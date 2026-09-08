import HotSpots.Foundations.TangentProjection

/-! The norm and normalization derivatives at every positive radial point. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace HotSpots.SphereAnalysis

variable {d : ℕ}

theorem norm_pos_smul {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere d) :
    ‖r • (u : Space d)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, sphere_norm, mul_one]

theorem pos_smul_ne_zero {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere d) :
    r • (u : Space d) ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_pos_smul hr u]
  exact hr.ne'

theorem norm_hasFDerivAt_pos_smul {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere d) :
    HasFDerivAt (fun x : Space d => ‖x‖) (innerSL ℝ (u : Space d)) (r • (u : Space d)) := by
  have hh := norm_hasFDerivAt (pos_smul_ne_zero hr u)
  rw [norm_pos_smul hr u] at hh
  have he : r⁻¹ • innerSL ℝ (r • (u : Space d)) = innerSL ℝ (u : Space d) := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  rw [he] at hh
  exact hh

theorem normalize_hasFDerivAt_pos_smul {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere d) :
    HasFDerivAt normalize (r⁻¹ • tangentProjection u) (r • (u : Space d)) := by
  have hn := norm_hasFDerivAt_pos_smul hr u
  have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-(r ^ 2)⁻¹) ‖r • (u : Space d)‖ := by
    rw [norm_pos_smul hr u]
    exact hasDerivAt_inv hr.ne'
  have hh := (hi.comp_hasFDerivAt (r • (u : Space d)) hn).smul (hasFDerivAt_id (r • (u : Space d)))
  have he : ‖r • (u : Space d)‖⁻¹ • ContinuousLinearMap.id ℝ (Space d) +
      ((-(r ^ 2)⁻¹) • innerSL ℝ (u : Space d)).smulRight (r • (u : Space d)) =
        r⁻¹ • tangentProjection u := by
    ext v
    simp only [norm_pos_smul hr u, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, tangentProjection_apply, smul_sub, smul_smul, smul_eq_mul]
    have hc : (-(r ^ 2)⁻¹ * inner ℝ (u : Space d) v) * r = - (r⁻¹ * inner ℝ (u : Space d) v) := by
      field_simp
    rw [hc, neg_smul]
    abel
  change HasFDerivAt normalize
    (‖r • (u : Space d)‖⁻¹ • ContinuousLinearMap.id ℝ (Space d) +
      ((-(r ^ 2)⁻¹) • innerSL ℝ (u : Space d)).smulRight (r • (u : Space d)))
      (r • (u : Space d)) at hh
  rw [he] at hh
  exact hh

end HotSpots.SphereAnalysis
