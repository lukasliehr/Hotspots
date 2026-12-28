import HotSpots.Barrel.HeatLift.BarrelRadialTime
import HotSpots.Sobolev.Approximation.LipschitzWeakGradient
import HotSpots.Regularity.DifferenceQuotients.WeakPartial
import HotSpots.Regularity.SmoothHeat.ClassicalDivergence

/-! Pointwise chain and flux identities for the radial time composition.
Only the actual first two time derivatives are used. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.Barrel
variable {p : ℕ}

theorem radialTime_comp_gradient (hp : 0 < p) (T : ℝ) {F : ℝ → ℝ}
    {w : Space p} {a : ℝ} (hF : HasDerivAt F a (radialTime p T w)) :
    gradient (F ∘ radialTime p T) w = (-a / (p : ℝ)) • w := by
  have hd := hF.comp_hasFDerivAt w (radialTime_hasFDerivAt hp T w)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,hd.fderiv,real_inner_smul_left]
  simp only [smul_apply,innerSL_apply_apply,smul_eq_mul]
  ring

def timeFlux (p : ℕ) (T : ℝ) (F : ℝ → ℝ) (w : Space p) : Space p :=
  (-F (radialTime p T w) / (p : ℝ)) • w

theorem timeFlux_component_deriv (hp : 0 < p) (T : ℝ) {F : ℝ → ℝ}
    {w : Space p} {a : ℝ} (hF : HasDerivAt F a (radialTime p T w)) (i : Fin p) :
    fderiv ℝ (fun v => timeFlux p T F v i) w (EuclideanSpace.single i 1) =
      a / (p : ℝ) ^ 2 * (w i) ^ 2 - F (radialTime p T w) / (p : ℝ) := by
  let e : Space p := EuclideanSpace.single i 1
  have hd := hF.comp_hasFDerivAt w (radialTime_hasFDerivAt hp T w)
  have hi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i).hasFDerivAt (x := w)
  have hprod := (hd.mul hi).const_smul (-1 / (p : ℝ))
  have he : (fun v : Space p => (-1 / (p : ℝ)) • ((F ∘ radialTime p T) v * v i)) =
      (fun v => timeFlux p T F v i) := by
    funext v
    simp only [timeFlux,Function.comp_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  change HasFDerivAt (fun v : Space p => (-1 / (p : ℝ)) •
    ((F ∘ radialTime p T) v * v i)) _ w at hprod
  rw [he] at hprod
  rw [hprod.fderiv]
  change (-1 / (p : ℝ)) * (F (radialTime p T w) * (EuclideanSpace.single i (1 : ℝ)) i +
    w i * (a * ((-1 / (p : ℝ)) * inner ℝ w (EuclideanSpace.single i 1)))) = _
  simp only [EuclideanSpace.inner_single_right,EuclideanSpace.single_apply,
    ite_true,map_one,mul_one,conj_trivial]
  ring

theorem timeFlux_divergence (hp : 0 < p) (T : ℝ) {F : ℝ → ℝ}
    {w : Space p} {a : ℝ} (hF : HasDerivAt F a (radialTime p T w)) :
    coordinateDivergence (timeFlux p T F) w =
      ‖w‖ ^ 2 / (p : ℝ) ^ 2 * a - F (radialTime p T w) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [coordinateDivergence,timeFlux_component_deriv hp T hF,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← EuclideanSpace.real_norm_sq_eq]
  field_simp [hp']
  <;> ring

end HotSpots.Barrel
