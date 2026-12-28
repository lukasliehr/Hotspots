import HotSpots.Regularity.Elliptic.ChartJacobian

/-! The coefficient of the pulled-back weighted energy is the actual
weight times inverse-Jacobian times inverse-transpose-Jacobian. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.SmoothVolumeChart
variable {d : ℕ}

def realAdjoint (d : ℕ) : (Space d →L[ℝ] Space d) →L[ℝ] (Space d →L[ℝ] Space d) :=
  ({ toFun := fun A => A.adjoint
     map_add' A B := ContinuousLinearMap.adjoint.map_add A B
     map_smul' c A := by
       simpa only [map_smulₛₗ, starRingEnd_apply, star_trivial, RingHom.id_apply] using
         ContinuousLinearMap.adjoint.map_smulₛₗ c A } :
    (Space d →L[ℝ] Space d) →ₗ[ℝ] (Space d →L[ℝ] Space d)).mkContinuous 1
      (fun A => by simpa only [one_mul] using! (ContinuousLinearMap.adjoint.norm_map A).le)

def ellipticMatrix (T : SmoothVolumeChart d) (w : Space d → ℝ) (x : Space d) :
    Space d →L[ℝ] Space d :=
  w (T.homeomorph x) • (T.inverseJacobian x).comp (T.inverseJacobian x).adjoint

theorem ellipticMatrix_smooth (T : SmoothVolumeChart d) {w : Space d → ℝ}
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (T.ellipticMatrix w) :=
  (hw.comp T.smooth).smul (T.inverseJacobian_smooth.clm_comp
    ((realAdjoint d).contDiff.comp T.inverseJacobian_smooth))

theorem ellipticMatrix_energy (T : SmoothVolumeChart d) (w : Space d → ℝ) (x z : Space d) :
    inner ℝ (T.ellipticMatrix w x z) z = w (T.homeomorph x) * ‖(T.inverseJacobian x).adjoint z‖ ^ 2 := by
  change inner ℝ (w (T.homeomorph x) • T.inverseJacobian x ((T.inverseJacobian x).adjoint z)) z = _
  rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem ellipticMatrix_pullback (T : SmoothVolumeChart d) (w : Space d → ℝ) (x v z : Space d) :
    inner ℝ (T.ellipticMatrix w x ((T.jacobian x).adjoint v)) z =
      w (T.homeomorph x) * inner ℝ v ((T.inverseJacobian x).adjoint z) := by
  change inner ℝ (w (T.homeomorph x) • T.inverseJacobian x
    ((T.inverseJacobian x).adjoint ((T.jacobian x).adjoint v))) z = _
  rw [T.inverseJacobian_adjoint_jacobian_adjoint, real_inner_smul_left,
    ← ContinuousLinearMap.adjoint_inner_right]

theorem norm_le_jacobian_mul_inverse_adjoint (T : SmoothVolumeChart d) (x z : Space d) :
    ‖z‖ ≤ ‖T.jacobian x‖ * ‖(T.inverseJacobian x).adjoint z‖ := by
  have h := ((T.jacobian x).adjoint).le_opNorm ((T.inverseJacobian x).adjoint z)
  rw [T.jacobian_adjoint_inverseJacobian_adjoint, ContinuousLinearMap.adjoint.norm_map] at h
  exact h

theorem ellipticMatrix_elliptic (T : SmoothVolumeChart d) (w : Space d → ℝ)
    {x : Space d} {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hw : a ≤ w (T.homeomorph x)) (hJ : ‖T.jacobian x‖ ≤ M) (z : Space d) :
    (a / M ^ 2) * ‖z‖ ^ 2 ≤ inner ℝ (T.ellipticMatrix w x z) z := by
  rw [ellipticMatrix_energy]
  have hn : ‖z‖ ≤ M * ‖(T.inverseJacobian x).adjoint z‖ :=
    (T.norm_le_jacobian_mul_inverse_adjoint x z).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  have hs : ‖z‖ ^ 2 ≤ M ^ 2 * ‖(T.inverseJacobian x).adjoint z‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hp := mul_le_mul_of_nonneg_left hs ha.le
  have hw' := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖(T.inverseJacobian x).adjoint z‖)
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  apply (mul_le_mul_iff_left₀ hM2).mp
  calc
    (a / M ^ 2) * ‖z‖ ^ 2 * M ^ 2 = a * ‖z‖ ^ 2 := by field_simp
    _ ≤ a * (M ^ 2 * ‖(T.inverseJacobian x).adjoint z‖ ^ 2) := hp
    _ ≤ (w (T.homeomorph x) * ‖(T.inverseJacobian x).adjoint z‖ ^ 2) * M ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hw' hM2.le]

end HotSpots.SmoothVolumeChart
