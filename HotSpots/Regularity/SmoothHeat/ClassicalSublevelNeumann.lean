import HotSpots.Regularity.SmoothHeat.ClassicalChartNormal

/-! The classical Neumann boundary condition on a smooth regular sublevel
is a consequence of the actual all-H1-test equation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
open Rectangles
variable {n : ℕ} {q w f : Space (n + 1) → ℝ} {c : ℝ}
  {Du : Space (n + 1) → Space (n + 1)}

theorem NeumannEquation.classical_boundary
    (he : NeumannEquation {y | q y < c} w Du f)
    (hq : ContDiff ℝ ∞ q) (hw : ContDiff ℝ 1 w)
    (hDu : ContDiff ℝ 1 Du) (hf : Continuous f)
    {x : Space (n + 1)} (hx : q x = c) (hr : gradient q x ≠ 0) (hp : 0 < w x) :
    inner ℝ (Du x) (NormalCoordinates.unitNormal (gradient q x)) = 0 := by
  obtain ⟨T, hT, R, hR, hgeom⟩ := regular_sublevel_chart hq x hr
  have hsub : halfBox n R ⊆ fullBox (n + 1) R := by
    rw [halfBox_eq_halfSpace_inter hR]
    exact inter_subset_right
  have hUD : T.homeomorph.symm ⁻¹' halfBox n R ⊆ {y | q y < c} := by
    intro y hy
    have hp := (halfBox_mem n R (T.homeomorph.symm y)).mp hy
    have h := (hgeom _ (hsub hy)).mpr hp.2.1
    simpa only [Homeomorph.apply_symm_apply, hx, Set.mem_ofPred_eq] using! h
  have hcover : {y | q y < c} ∩ (T.homeomorph.symm ⁻¹' fullBox (n + 1) R) ⊆
      T.homeomorph.symm ⁻¹' halfBox n R := by
    intro y hy
    change T.homeomorph.symm y ∈ halfBox n R
    rw [halfBox_eq_halfSpace_inter hR]
    refine ⟨?_, hy.2⟩
    apply (hgeom _ hy.2).mp
    simpa only [Homeomorph.apply_symm_apply, hx, Set.mem_ofPred_eq] using! hy.1
  have hflux := he.chart_classical_flux T hR hw hDu hf hUD hcover
  rw [hT, real_inner_smul_left] at hflux
  have hz : inner ℝ (Du x)
      ((T.inverseJacobian 0).adjoint (EuclideanSpace.single (Fin.last n) 1)) = 0 :=
    (mul_eq_zero.mp hflux).resolve_left hp.ne'
  obtain ⟨a, ha⟩ := T.gradient_normal_form (hq.of_le (by simp)) hR
    (fun y hy => by simpa only [hT] using hgeom y hy)
  rw [hT] at ha
  rw [NormalCoordinates.unitNormal, real_inner_smul_right, ha, real_inner_smul_right, hz,
    mul_zero, mul_zero]

end HotSpots
