import HotSpots.Foundations.RadialProjectionGradient
import HotSpots.Foundations.SmoothTransitionBounds

/-! A fixed smooth cutoff for spherical extension, zero near the origin. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

def profile (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 1)

def cutoff (R : ℝ) (z : Space n) : ℝ := profile (‖z‖ / R)

def extension (R : ℝ) (F : Space n → ℝ) (z : Space n) : ℝ :=
  cutoff R z * pullback R F z

theorem profile_contDiff : ContDiff ℝ ∞ profile := by unfold profile; fun_prop

theorem profile_bounds (s : ℝ) : 0 ≤ profile s ∧ profile s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem profile_zero {s : ℝ} (hs : s ≤ 1 / 4) : profile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem profile_one {s : ℝ} (hs : 1 / 2 ≤ s) : profile s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_zero {R : ℝ} (hR : 0 < R) {z : Space n} (hz : ‖z‖ ≤ R / 4) : cutoff R z = 0 := by
  apply profile_zero
  exact (div_le_iff₀ hR).mpr (by linarith)

theorem cutoff_one {R : ℝ} (hR : 0 < R) {z : Space n} (hz : R / 2 ≤ ‖z‖) : cutoff R z = 1 := by
  apply profile_one
  exact (le_div_iff₀ hR).mpr (by linarith)

theorem cutoff_eventually_zero {R : ℝ} (hR : 0 < R) {z : Space n} (hz : ‖z‖ < R / 4) :
    cutoff R =ᶠ[𝓝 z] (fun _ : Space n => 0) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  exact cutoff_zero hR hw.le

theorem cutoff_eventually_one {R : ℝ} (hR : 0 < R) {z : Space n} (hz : R / 2 < ‖z‖) :
    cutoff R =ᶠ[𝓝 z] (fun _ : Space n => 1) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
  exact cutoff_one hR hw.le

theorem cutoff_contDiff {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (cutoff (n := n) R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq
      (cutoff_eventually_zero hR (by simpa using (show (0 : ℝ) < R / 4 by positivity)))
  · exact profile_contDiff.contDiffAt.comp z ((contDiffAt_norm ℝ hz).div_const R)

theorem extension_eventually_zero {R : ℝ} (hR : 0 < R) (F : Space n → ℝ)
    {z : Space n} (hz : ‖z‖ < R / 4) : extension R F =ᶠ[𝓝 z] (fun _ : Space n => 0) := by
  filter_upwards [cutoff_eventually_zero hR hz] with w hw
  simp only [extension, hw, zero_mul]

theorem extension_contDiff {R : ℝ} (hR : 0 < R) {F : Space n → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (extension R F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : ‖z‖ < R / 4
  · exact contDiffAt_const.congr_of_eventuallyEq (extension_eventually_zero hR F hz)
  · have hz0 : z ≠ 0 := by intro he; simp only [he, norm_zero] at hz; exact hz (by positivity)
    exact ((cutoff_contDiff hR).of_le (by decide)).contDiffAt.mul (pullback_contDiffAt hF R hz0)

theorem extension_eq_pullback {R : ℝ} (hR : 0 < R) (F : Space n → ℝ)
    {z : Space n} (hz : R / 2 ≤ ‖z‖) : extension R F z = pullback R F z := by
  rw [extension, cutoff_one hR hz, one_mul]

theorem extension_radial_derivative_zero {R : ℝ} (hR : 0 < R) {F : Space n → ℝ}
    (hF : Differentiable ℝ F) {z : Space n} (hz : R / 2 < ‖z‖) :
    inner ℝ z (gradient (extension R F) z) = 0 := by
  have hlocal : extension R F =ᶠ[𝓝 z] pullback R F := by
    filter_upwards [cutoff_eventually_one hR hz] with w hw
    simp only [extension, hw, one_mul]
  have hg : gradient (extension R F) z = gradient (pullback R F) z := by
    unfold gradient
    rw [hlocal.fderiv_eq]
  rw [hg]
  exact pullback_radial_derivative_zero hF R (norm_pos_iff.mp (lt_trans (by positivity) hz))

theorem extension_boundary_value {R : ℝ} (hR : 0 < R) (F : Space n → ℝ)
    {z : Space n} (hz : ‖z‖ = R) : extension R F z = F z := by
  rw [extension_eq_pullback hR F (by rw [hz]; linarith), pullback, project, ← hz, norm_smul_normalize]

end HotSpots.RadialProjection
