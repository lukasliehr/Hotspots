import HotSpots.Foundations.BoundaryCutoffLaplacian

/-! The cutoff error is controlled by the radial deficit everywhere on the ball. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric Laplacian
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

theorem cutoff_laplacian_deficit_bound {R M₁ M₂ : ℝ} (hn : 0 < n) (hR : 0 < R)
    (hRn : R ^ 2 = 4 * (n : ℝ)) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ s, |deriv profile s| ≤ M₁) (hb₂ : ∀ s, |deriv (deriv profile) s| ≤ M₂)
    (z : Space n) (hz : ‖z‖ ≤ R) :
    |(Δ (cutoff R)) z| ≤ (M₁ + M₂) * (1 + R ^ 2 - ‖z‖ ^ 2) / n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdef : 0 ≤ R ^ 2 - ‖z‖ ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hR.le).mpr hz)
  have hfactor : 0 ≤ 1 + R ^ 2 - ‖z‖ ^ 2 := by linarith
  have hJ : 0 ≤ (M₁ + M₂) * (1 + R ^ 2 - ‖z‖ ^ 2) / n := by positivity
  by_cases hz₀ : ‖z‖ < R / 4
  · rw [cutoff_laplacian_inner_zero hR hz₀, abs_zero]
    exact hJ
  by_cases hz₁ : R / 2 < ‖z‖
  · rw [cutoff_laplacian_outer_zero hR hz₁, abs_zero]
    exact hJ
  have hlow : R / 4 ≤ ‖z‖ := le_of_not_gt hz₀
  have hupp : ‖z‖ ≤ R / 2 := le_of_not_gt hz₁
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hlow
  let u : Polar.UnitSphere n := ⟨normalize z, normalize_mem_sphere (norm_pos_iff.mp hzpos)⟩
  have heq : ‖z‖ • (u : Space n) = z := norm_smul_normalize z
  have hbound := cutoff_laplacian_bound hn hR hRn hlow hM₁ hM₂ hb₁ hb₂ u
  rw [heq] at hbound
  have hratio : 1 ≤ (1 + R ^ 2 - ‖z‖ ^ 2) / n := by
    apply (le_div_iff₀ hn').mpr
    have hh := (sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ R / 2)).mpr hupp
    nlinarith
  calc
    _ ≤ M₁ + M₂ := hbound
    _ ≤ (M₁ + M₂) * ((1 + R ^ 2 - ‖z‖ ^ 2) / n) :=
      le_mul_of_one_le_right (add_nonneg hM₁ hM₂) hratio
    _ = _ := by ring

end HotSpots.RadialProjection
