import HotSpots.Foundations.ChangedStepResolvent
import HotSpots.Foundations.RelativeIntegralDifference

/-! The exact density residual after subtracting the two variational equations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W V : Weight D)

def residualIntegrand (h : ℝ) (f : ScalarL2 W) (u e : graph W) (x : Space d) : ℝ :=
  (f x - scalarMap W u x) * scalarMap W e x - h * inner ℝ (gradientMap W u x) (gradientMap W e x)

theorem residualIntegrand_integrable (h : ℝ) (f : ScalarL2 W) (u e : graph W) :
    Integrable (residualIntegrand W h f u e) V.measure :=
  (((W.memLp_changed V f).sub (W.memLp_changed V (scalarMap W u))).integrable_mul
    (W.memLp_changed V (scalarMap W e))).sub
      ((W.inner_integrable_changed V (gradientMap W u) (gradientMap W e)).const_mul h)

theorem residualIntegrand_integral (h : ℝ) (f : ScalarL2 W) (u e : graph W) :
    (∫ x, residualIntegrand W h f u e x ∂V.measure) =
      inner ℝ (W.changeL2 V f) (W.changeL2 V (scalarMap W e)) -
        stepPair V h (changeWeight W V u) (changeWeight W V e) := by
  have hf : Integrable (fun x => f x * scalarMap W e x) V.measure :=
    (W.memLp_changed V f).integrable_mul (W.memLp_changed V (scalarMap W e))
  have hu : Integrable (fun x => scalarMap W u x * scalarMap W e x) V.measure :=
    (W.memLp_changed V (scalarMap W u)).integrable_mul (W.memLp_changed V (scalarMap W e))
  have hg := W.inner_integrable_changed V (gradientMap W u) (gradientMap W e)
  simp only [stepPair, energy, changeWeight_scalar, changeWeight_gradient, W.changeL2_inner V]
  rw [show residualIntegrand W h f u e = (fun x =>
    (f x * scalarMap W e x - scalarMap W u x * scalarMap W e x) -
      h * inner ℝ (gradientMap W u x) (gradientMap W e x)) by
        funext x; unfold residualIntegrand; ring]
  have hfu : Integrable (fun x => f x * scalarMap W e x - scalarMap W u x * scalarMap W e x) V.measure := hf.sub hu
  rw [integral_sub hfu (hg.const_mul h), integral_sub hf hu, integral_const_mul]
  simp only [RCLike.inner_apply, conj_trivial]
  have hm (a b : Space d → ℝ) : (∫ x, b x * a x ∂V.measure) = ∫ x, a x * b x ∂V.measure := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  rw [hm (fun x => f x) (fun x => scalarMap W e x),
    hm (fun x => scalarMap W u x) (fun x => scalarMap W e x)]
  ring

theorem changedStep_residual_integral (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    let u := neumannStepLift W h hh f
    let e := changedStepLift W V h hh f - u
    stepPair V h (changeWeight W V e) (changeWeight W V e) =
      ∫ x in D, ((V.density x : ℝ) - (W.density x : ℝ)) *
        ((f x - scalarMap W u x) * scalarMap W e x -
          h * inner ℝ (gradientMap W u x) (gradientMap W e x)) := by
  intro u e
  have hr := changedStep_residual W V h hh f
  change stepPair V h (changeWeight W V e) (changeWeight W V e) = _ at hr
  have hb := residualIntegrand_integral W W h f u e
  have hp := residualIntegrand_integral W V h f u e
  have hi := W.integral_difference V (residualIntegrand_integrable W W h f u e)
    (residualIntegrand_integrable W V h f u e)
  have heW (g : ScalarL2 W) : W.changeL2 W g = g := by
    rw [BoundedWeight.changeL2_apply, W.fromBase_toBase]
  have heG (g : graph W) : changeWeight W W g = g := by
    apply toBaseGraph_injective W
    rw [changeWeight_toBase]
  rw [heW, heW, heG, heG] at hb
  rw [hp, hb] at hi
  change _ = ∫ x, ((V.density x : ℝ) - (W.density x : ℝ)) * residualIntegrand W h f u e x
    ∂volume.restrict D
  rw [← hi]
  linarith only [hr]

end HotSpots.WeightedSobolev
