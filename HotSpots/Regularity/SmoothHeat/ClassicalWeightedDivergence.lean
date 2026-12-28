import HotSpots.Regularity.SmoothHeat.ClassicalDivergence
import HotSpots.Regularity.SmoothHeat.ClassicalNeumannRepresentative
import HotSpots.Heat.Gradient.GradientDifferential

/-! The classical weighted divergence calculation and the interior equation
obtained from the actual all-H1-test Neumann identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Laplacian
open scoped ContDiff

namespace HotSpots
open ClassicalPDE
variable {d : ℕ} {D : Set (Space d)} {w U v f : Space d → ℝ}
  {V : Space d → Space d}

theorem gradient_coordinate (v : Space d → ℝ) (x : Space d) (i : Fin d) :
    gradient v x i = directional (EuclideanSpace.single i 1) v x := by
  calc
    _ = inner ℝ (EuclideanSpace.single i 1) (gradient v x) := by
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    _ = inner ℝ (gradient v x) (EuclideanSpace.single i 1) := real_inner_comm _ _
    _ = _ := inner_gradient_left

theorem coordinateDivergence_gradient (hv : ContDiff ℝ 2 v) (x : Space d) :
    coordinateDivergence (gradient v) x = (Δ v) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  unfold coordinateDivergence
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => gradient v y i) = directional (EuclideanSpace.single i 1) v :=
    funext fun y => gradient_coordinate v y i
  rw [he, iteratedFDeriv_two_apply]
  simpa only [EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one, directional] using!
    directional_second hv.contDiffAt (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

theorem coordinateDivergence_smul (hw : ContDiff ℝ 1 w) (hV : ContDiff ℝ 1 V)
    (x : Space d) :
    coordinateDivergence (fun y => w y • V y) x =
      w x * coordinateDivergence V x + inner ℝ (V x) (gradient w x) := by
  let e : Fin d → Space d := fun i => EuclideanSpace.single i 1
  have he (i : Fin d) :
      fderiv ℝ (fun y => (w y • V y) i) x (e i) =
        w x * fderiv ℝ (fun y => V y i) x (e i) +
          V x i * fderiv ℝ w x (e i) := by
    change directional (e i) (fun y => w y * V y i) x = _
    rw [directional_mul (hw.differentiable (by norm_num) x)
      ((coordinate_component_contDiff hV i).differentiable (by norm_num) x)]
    unfold directional
    ring
  have hs : (∑ i : Fin d, V x i * fderiv ℝ w x (e i)) =
      inner ℝ (V x) (gradient w x) := by
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, e] using
      coordinate_gradient_pairing (V x) w x
  change (∑ i : Fin d, fderiv ℝ (fun y => (w y • V y) i) x (e i)) = _
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  rfl

theorem gradient_exp_neg {x : Space d} (hU : DifferentiableAt ℝ U x) :
    gradient (fun y => Real.exp (-U y)) x =
      -Real.exp (-U x) • gradient U x := by
  have hd : HasFDerivAt (fun y => Real.exp (-U y))
      (Real.exp (-U x) • -fderiv ℝ U x) x := by
    simpa only [Pi.neg_apply] using! hU.hasFDerivAt.neg.exp
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left, hd.fderiv]
  simp

theorem coordinateDivergence_weighted_gradient (hU : ContDiff ℝ 1 U)
    (hv : ContDiff ℝ 2 v) (x : Space d) :
    coordinateDivergence (fun y => Real.exp (-U y) • gradient v y) x =
      Real.exp (-U x) * ((Δ v) x - inner ℝ (gradient U x) (gradient v x)) := by
  have hgv : ContDiff ℝ 1 (gradient v) :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.contDiff.comp
      (hv.fderiv_right (by norm_num))
  rw [coordinateDivergence_smul hU.neg.exp hgv, coordinateDivergence_gradient hv,
    gradient_exp_neg (hU.differentiable (by norm_num) x), real_inner_smul_right,
    real_inner_comm (gradient v x) (gradient U x)]
  ring

theorem NeumannEquation.classical_interior (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : ContDiff ℝ 1 U) (hv : ContDiff ℝ 2 v) (hf : Continuous f)
    (he : NeumannEquation D (fun x => Real.exp (-U x)) (gradient v) f) :
    ∀ x ∈ D, (Δ v) x - inner ℝ (gradient U x) (gradient v x) = -f x := by
  have hgv : ContDiff ℝ 1 (gradient v) :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.contDiff.comp
      (hv.fderiv_right (by norm_num))
  have hV : ContDiff ℝ 1 (fun y => Real.exp (-U y) • gradient v y) := by
    simpa only [Pi.neg_apply, Pi.smul_apply] using! hU.neg.exp.smul hgv
  have hF : Continuous (fun y => Real.exp (-U y) * f y) := by
    simpa only [Pi.neg_apply, Pi.mul_apply] using! hU.neg.exp.continuous.mul hf
  have hdiv := coordinateDivergence_eq_neg hD hb hV hF (fun φ =>
      he φ (gradient φ) (hasH1Gradient_test φ.smooth φ.compact))
  intro x hx
  have hh := hdiv x hx
  rw [coordinateDivergence_weighted_gradient hU hv] at hh
  have hp := Real.exp_pos (-U x)
  nlinarith

end HotSpots
