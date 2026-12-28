import HotSpots.Regularity.Extension.SmoothVolumeChart

/-! Actual derivatives of a smooth chart and its inverse satisfy both
inverse identities, including the corresponding transposed identities. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.SmoothVolumeChart
variable {d : ℕ}

def jacobian (T : SmoothVolumeChart d) (x : Space d) : Space d →L[ℝ] Space d :=
  fderiv ℝ T.homeomorph x

def inverseJacobian (T : SmoothVolumeChart d) (x : Space d) : Space d →L[ℝ] Space d :=
  fderiv ℝ T.homeomorph.symm (T.homeomorph x)

theorem jacobian_smooth (T : SmoothVolumeChart d) : ContDiff ℝ ∞ T.jacobian :=
  T.smooth.fderiv_right (by simp)

theorem inverseJacobian_smooth (T : SmoothVolumeChart d) : ContDiff ℝ ∞ T.inverseJacobian :=
  (T.inverse_smooth.fderiv_right (by simp)).comp T.smooth

theorem inverseJacobian_comp_jacobian (T : SmoothVolumeChart d) (x : Space d) :
    (T.inverseJacobian x).comp (T.jacobian x) = ContinuousLinearMap.id ℝ (Space d) := by
  have h := (((T.inverse_smooth.differentiable (by simp)) (T.homeomorph x)).hasFDerivAt).comp x
    (((T.smooth.differentiable (by simp)) x).hasFDerivAt)
  have he : (fun y => T.homeomorph.symm (T.homeomorph y)) = (id : Space d → Space d) :=
    funext T.homeomorph.symm_apply_apply
  change HasFDerivAt (fun y => T.homeomorph.symm (T.homeomorph y))
    ((T.inverseJacobian x).comp (T.jacobian x)) x at h
  rw [he] at h
  exact h.unique (hasFDerivAt_id x)

theorem jacobian_comp_inverseJacobian (T : SmoothVolumeChart d) (x : Space d) :
    (T.jacobian x).comp (T.inverseJacobian x) = ContinuousLinearMap.id ℝ (Space d) := by
  have h := T.symm.inverseJacobian_comp_jacobian (T.homeomorph x)
  simpa only [SmoothVolumeChart.symm, jacobian, inverseJacobian, Homeomorph.apply_symm_apply,
    Homeomorph.symm_apply_apply, Homeomorph.symm_symm] using! h

theorem inverseJacobian_adjoint_jacobian_adjoint (T : SmoothVolumeChart d) (x z : Space d) :
    (T.inverseJacobian x).adjoint ((T.jacobian x).adjoint z) = z := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have he := congrArg (fun A : Space d →L[ℝ] Space d => A v) (T.jacobian_comp_inverseJacobian x)
  exact congrArg (fun y => inner ℝ z y) he

theorem jacobian_adjoint_inverseJacobian_adjoint (T : SmoothVolumeChart d) (x z : Space d) :
    (T.jacobian x).adjoint ((T.inverseJacobian x).adjoint z) = z := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have he := congrArg (fun A : Space d →L[ℝ] Space d => A v) (T.inverseJacobian_comp_jacobian x)
  exact congrArg (fun y => inner ℝ z y) he

end HotSpots.SmoothVolumeChart
