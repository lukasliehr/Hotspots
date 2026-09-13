import HotSpots.Foundations.SphereNormalizationDerivative
import HotSpots.Foundations.AmbientRadialCalculus

/-! The spherical projection and the exact tangential gradient of its pullback. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

def project (R : ℝ) (z : Space n) : Space n := R • normalize z

def pullback (R : ℝ) (F : Space n → ℝ) (z : Space n) : ℝ := F (project R z)

theorem project_pos_smul (R : ℝ) {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere n) :
    project R (r • (u : Space n)) = R • (u : Space n) := by
  rw [project, normalize_pos_smul hr u]

theorem project_contDiffAt (R : ℝ) {z : Space n} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (project R) z := by
  have hn : ContDiffAt ℝ ∞ (fun w : Space n => ‖w‖⁻¹) z :=
    (contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)
  have hh : ContDiffAt ℝ ∞ (fun w : Space n => ‖w‖⁻¹ • w) z := hn.smul contDiffAt_id
  exact hh.const_smul R

theorem project_hasFDerivAt (R : ℝ) {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere n) :
    HasFDerivAt (project R) ((R / r) • tangentProjection u) (r • (u : Space n)) := by
  change HasFDerivAt (fun z : Space n => R • SphereAnalysis.normalize z)
    ((R / r) • tangentProjection u) (r • (u : Space n))
  have hh := (normalize_hasFDerivAt_pos_smul hr u).fun_const_smul R
  simpa only [project, Pi.smul_apply, smul_smul, div_eq_mul_inv] using hh

theorem pullback_contDiffAt {F : Space n → ℝ} (hF : ContDiff ℝ 2 F)
    (R : ℝ) {z : Space n} (hz : z ≠ 0) : ContDiffAt ℝ 2 (pullback R F) z :=
  hF.contDiffAt.comp z ((project_contDiffAt R hz).of_le (by decide))

theorem gradient_pos_smul {F : Space n → ℝ} (hF : Differentiable ℝ F)
    (R : ℝ) {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere n) :
    gradient (pullback R F) (r • (u : Space n)) =
      (R / r) • tangentProjection u (gradient F (R • (u : Space n))) := by
  have hh := (hF (project R (r • (u : Space n)))).hasFDerivAt.comp
    (r • (u : Space n)) (project_hasFDerivAt R hr u)
  rw [project_pos_smul R hr u] at hh
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  change fderiv ℝ (F ∘ project R) (r • (u : Space n)) v = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_eq_mul,
    ← inner_gradient_left, real_inner_smul_left, tangentProjection_inner]

theorem gradient_formula {F : Space n → ℝ} (hF : Differentiable ℝ F)
    (R : ℝ) {z : Space n} (hz : z ≠ 0) :
    gradient (pullback R F) z = (R / ‖z‖) •
      (gradient F (project R z) - inner ℝ (normalize z) (gradient F (project R z)) • normalize z) := by
  let u : Polar.UnitSphere n := ⟨normalize z, normalize_mem_sphere hz⟩
  have hh := gradient_pos_smul hF R (norm_pos_iff.mpr hz) u
  change gradient (pullback R F) (‖z‖ • normalize z) = _ at hh
  rw [norm_smul_normalize] at hh
  exact hh

theorem tangentProjection_norm_le (u : Polar.UnitSphere n) (v : Space n) :
    ‖tangentProjection u v‖ ≤ ‖v‖ := by
  have hh := norm_radial_add_tangent u (inner ℝ (u : Space n) v) v
  have he : inner ℝ (u : Space n) v • (u : Space n) + tangentProjection u v = v := by
    rw [tangentProjection_apply]
    abel
  rw [he] at hh
  nlinarith [norm_nonneg v, norm_nonneg (tangentProjection u v), sq_nonneg (inner ℝ (u : Space n) v)]

theorem pullback_gradient_bound {F : Space n → ℝ} (hF : Differentiable ℝ F)
    {R L : ℝ} (hR : 0 ≤ R) {r : ℝ} (hr : 0 < r) (u : Polar.UnitSphere n)
    (hb : ‖gradient F (R • (u : Space n))‖ ≤ L) :
    ‖gradient (pullback R F) (r • (u : Space n))‖ ≤ (R / r) * L := by
  rw [gradient_pos_smul hF R hr u, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hR hr.le)]
  exact mul_le_mul_of_nonneg_left ((tangentProjection_norm_le u _).trans hb) (div_nonneg hR hr.le)

theorem pullback_radial_derivative_zero {F : Space n → ℝ} (hF : Differentiable ℝ F)
    (R : ℝ) {z : Space n} (hz : z ≠ 0) :
    inner ℝ z (gradient (pullback R F) z) = 0 := by
  let u : Polar.UnitSphere n := ⟨normalize z, normalize_mem_sphere hz⟩
  have he : ‖z‖ • (u : Space n) = z := norm_smul_normalize z
  have hh := gradient_pos_smul hF R (norm_pos_iff.mpr hz) u
  rw [he] at hh
  rw [hh, ← he, real_inner_smul_left, real_inner_smul_right, inner_tangentProjection]
  ring

end HotSpots.RadialProjection
