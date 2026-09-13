import HotSpots.Foundations.BoundaryRadialCutoff
import HotSpots.Foundations.EmpiricalOU

/-! Initial error of the spherical extension is controlled by the radial deficit. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

theorem project_distance {R : ℝ} {z : Space n} (hz : z ≠ 0) (hbound : ‖z‖ ≤ R) :
    ‖project R z - z‖ = R - ‖z‖ := by
  let u : Polar.UnitSphere n := ⟨normalize z, normalize_mem_sphere hz⟩
  have he : ‖z‖ • (u : Space n) = z := norm_smul_normalize z
  rw [← he, project_pos_smul R (norm_pos_iff.mpr hz) u, ← sub_smul, norm_smul,
    Real.norm_eq_abs, sphere_norm, mul_one, abs_of_nonneg (sub_nonneg.mpr hbound)]
  rw [he]

theorem extension_initial_bound {F : Space n → ℝ} {R C D : ℝ}
    (hn : 0 < n) (hR : 0 < R) (hRn : R ^ 2 = 4 * (n : ℝ)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ z, |F z| ≤ C)
    (hL : ∀ x y, |F x - F y| ≤ (2 * D / R) * ‖x - y‖)
    (z : Space n) (hz : ‖z‖ ≤ R) :
    |extension R F z - F z| ≤ (2 * C + 2 * D) * (R ^ 2 - ‖z‖ ^ 2) / n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdef : 0 ≤ R ^ 2 - ‖z‖ ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hR.le).mpr hz)
  have hfactor : 0 ≤ (R ^ 2 - ‖z‖ ^ 2) / n := div_nonneg hdef hn'.le
  by_cases hi : ‖z‖ ≤ R / 2
  · have hratio : 1 ≤ (R ^ 2 - ‖z‖ ^ 2) / n := by
      apply (le_div_iff₀ hn').mpr
      have hh := (sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ R / 2)).mpr hi
      nlinarith
    have hc : |cutoff R z| ≤ 1 := by
      change |profile (‖z‖ / R)| ≤ 1
      rw [abs_of_nonneg (profile_bounds _).1]
      exact (profile_bounds _).2
    calc
      _ ≤ |cutoff R z| * |F (project R z)| + |F z| := by
        simpa only [extension, pullback, abs_mul] using abs_sub (extension R F z) (F z)
      _ ≤ 1 * C + C := add_le_add (mul_le_mul hc (hb _) (abs_nonneg _) (by norm_num)) (hb z)
      _ ≤ (2 * C + 2 * D) * ((R ^ 2 - ‖z‖ ^ 2) / n) := by
        have hp := le_mul_of_one_le_right (show 0 ≤ 2 * C by positivity) hratio
        nlinarith [mul_nonneg hD hfactor]
      _ = _ := by ring
  · have hlow : R / 2 ≤ ‖z‖ := (lt_of_not_ge hi).le
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlow)
    rw [extension_eq_pullback hR F hlow]
    have hr : (R - ‖z‖) / R ≤ (R ^ 2 - ‖z‖ ^ 2) / R ^ 2 := by
      calc
        _ = (R * (R - ‖z‖)) / R ^ 2 := by field_simp
        _ ≤ _ := (div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).mpr
          (by nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)])
    have hden : (R ^ 2 - ‖z‖ ^ 2) / R ^ 2 ≤ (R ^ 2 - ‖z‖ ^ 2) / n :=
      div_le_div_of_nonneg_left hdef hn' (by nlinarith)
    calc
      _ ≤ (2 * D / R) * ‖project R z - z‖ := hL _ _
      _ = (2 * D) * ((R - ‖z‖) / R) := by rw [project_distance hz0 hz]; ring
      _ ≤ (2 * D) * ((R ^ 2 - ‖z‖ ^ 2) / n) :=
        mul_le_mul_of_nonneg_left (hr.trans hden) (by positivity)
      _ ≤ (2 * C + 2 * D) * ((R ^ 2 - ‖z‖ ^ 2) / n) :=
        mul_le_mul_of_nonneg_right (by linarith) hfactor
      _ = _ := by ring

end HotSpots.RadialProjection
