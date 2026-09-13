import HotSpots.Foundations.BoundaryCutoffDerivatives
import HotSpots.Foundations.LaplacianProduct

/-! The cutoff Laplacian and the cancellation of the mixed radial/tangential derivative. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Laplacian InnerProductSpace
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

theorem cutoff_gradient {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (u : Polar.UnitSphere n) :
    gradient (cutoff R) (r • (u : Space n)) = deriv (scaledProfile R) r • (u : Space n) :=
  Barrel.radial_gradient_pos_smul ((scaledProfile_contDiff R).differentiable (by simp))
    (fun _ => rfl) hr u

theorem cutoff_laplacian {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (u : Polar.UnitSphere n) :
    (Δ (cutoff R)) (r • (u : Space n)) =
      deriv (deriv profile) (r / R) / R ^ 2 + ((n : ℝ) - 1) / r * (deriv profile (r / R) / R) := by
  rw [Barrel.radial_laplacian_pos_smul ((cutoff_contDiff hR).of_le (by decide))
    ((scaledProfile_contDiff R).of_le (by decide)) (fun _ => rfl) hr u,
    Barrel.radialLaplacianValue, scaledProfile_second_deriv, scaledProfile_deriv]

theorem cutoff_pullback_gradient_orthogonal {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {F : Space n → ℝ} (hF : Differentiable ℝ F) (u : Polar.UnitSphere n) :
    inner ℝ (gradient (cutoff R) (r • (u : Space n)))
      (gradient (pullback R F) (r • (u : Space n))) = 0 := by
  rw [cutoff_gradient hR hr u, gradient_pos_smul hF R hr u,
    real_inner_smul_left, real_inner_smul_right, inner_tangentProjection]
  ring

theorem extension_laplacian {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {F : Space n → ℝ} (hF : ContDiff ℝ 2 F) (u : Polar.UnitSphere n) :
    (Δ (extension R F)) (r • (u : Space n)) =
      cutoff R (r • (u : Space n)) * (Δ (pullback R F)) (r • (u : Space n)) +
      pullback R F (r • (u : Space n)) * (Δ (cutoff R)) (r • (u : Space n)) := by
  rw [show extension R F = (fun w => cutoff R w * pullback R F w) from rfl,
    laplacian_product ((cutoff_contDiff hR).of_le (by decide)).contDiffAt
      (pullback_contDiffAt hF R (pos_smul_ne_zero hr u)),
    cutoff_pullback_gradient_orthogonal hR hr (hF.differentiable (by norm_num)) u, mul_zero, add_zero]

theorem cutoff_laplacian_inner_zero {R : ℝ} (hR : 0 < R) {z : Space n} (hz : ‖z‖ < R / 4) :
    (Δ (cutoff R)) z = 0 := by
  rw [(laplacian_congr_nhds (cutoff_eventually_zero hR hz)).eq_of_nhds]
  simp

theorem cutoff_laplacian_outer_zero {R : ℝ} (hR : 0 < R) {z : Space n} (hz : R / 2 < ‖z‖) :
    (Δ (cutoff R)) z = 0 := by
  rw [(laplacian_congr_nhds (cutoff_eventually_one hR hz)).eq_of_nhds]
  simp

theorem cutoff_laplacian_bound {R r M₁ M₂ : ℝ} (hn : 0 < n) (hR : 0 < R)
    (hRn : R ^ 2 = 4 * (n : ℝ)) (hrlow : R / 4 ≤ r)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ s, |deriv profile s| ≤ M₁) (hb₂ : ∀ s, |deriv (deriv profile) s| ≤ M₂)
    (u : Polar.UnitSphere n) : |(Δ (cutoff R)) (r • (u : Space n))| ≤ M₁ + M₂ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hrlow
  have hcoef : ((n : ℝ) - 1) / (r * R) ≤ 1 := by
    apply (div_le_iff₀ (mul_pos hr hR)).mpr
    nlinarith [mul_nonneg (show 0 ≤ r - R / 4 by linarith) hR.le]
  have hsize : (1 : ℝ) ≤ R ^ 2 := by nlinarith
  rw [cutoff_laplacian hR hr u]
  calc
    _ ≤ |deriv (deriv profile) (r / R) / R ^ 2| +
        |((n : ℝ) - 1) / r * (deriv profile (r / R) / R)| := abs_add_le _ _
    _ ≤ M₂ / R ^ 2 + ((n : ℝ) - 1) / (r * R) * M₁ := by
      rw [abs_div, abs_of_nonneg (sq_nonneg R), abs_mul,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hn') hr.le),
        abs_div, abs_of_pos hR]
      apply add_le_add (div_le_div_of_nonneg_right (hb₂ _) (sq_nonneg _))
      calc
        _ ≤ ((n : ℝ) - 1) / r * (M₁ / R) :=
          mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hR).mpr (hb₁ _)) (by positivity)
        _ = _ := by ring
    _ ≤ M₂ + M₁ := add_le_add ((div_le_self hM₂ hsize))
      ((mul_le_mul_of_nonneg_right hcoef hM₁).trans_eq (one_mul _))
    _ = M₁ + M₂ := by ring

end HotSpots.RadialProjection
