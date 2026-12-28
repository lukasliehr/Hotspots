import HotSpots.Heat.Approximation.RelativeL2Change
import HotSpots.Heat.Approximation.InnerDomainResolventBasic

/-! The actual positive-step graph norm and its product Cauchy--Schwarz bound. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W V : Weight D)

theorem changeWeight_scalar (u : graph W) :
    scalarMap V (changeWeight W V u) = W.changeL2 V (scalarMap W u) := rfl

theorem changeWeight_gradient (u : graph W) :
    gradientMap V (changeWeight W V u) = W.changeL2 V (gradientMap W u) := rfl

theorem changeWeight_inverse (u : graph W) : changeWeight V W (changeWeight W V u) = u := by
  apply toBaseGraph_injective W
  rw [changeWeight_toBase, changeWeight_toBase]

def stepPair (h : ℝ) (u v : graph W) : ℝ :=
  inner ℝ (scalarMap W u) (scalarMap W v) + h * energy W u v

def stepSize (h : ℝ) (u : graph W) : ℝ := ‖ambientScale W (Real.sqrt h) u.val‖

theorem stepSize_nonneg (h : ℝ) (u : graph W) : 0 ≤ stepSize W h u := norm_nonneg _

theorem stepSize_sq {h : ℝ} (hh : 0 ≤ h) (u : graph W) :
    stepSize W h u ^ 2 = ‖scalarMap W u‖ ^ 2 + h * ‖gradientMap W u‖ ^ 2 := by
  rw [stepSize, ambientScale_norm_sq, Real.sq_sqrt hh]
  rfl

theorem stepPair_self {h : ℝ} (hh : 0 ≤ h) (u : graph W) :
    stepPair W h u u = stepSize W h u ^ 2 := by
  rw [stepPair, energy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, stepSize_sq W hh]

theorem scalar_le_stepSize {h : ℝ} (hh : 0 ≤ h) (u : graph W) :
    ‖scalarMap W u‖ ≤ stepSize W h u := by
  apply (sq_le_sq₀ (norm_nonneg _) (stepSize_nonneg W h u)).mp
  rw [stepSize_sq W hh]
  exact le_add_of_nonneg_right (mul_nonneg hh (sq_nonneg _))

theorem stepPair_sub_left (h : ℝ) (u v z : graph W) :
    stepPair W h (u - v) z = stepPair W h u z - stepPair W h v z := by
  simp only [stepPair, energy, map_sub, inner_sub_left]
  ring

theorem stepSize_product_bound {h : ℝ} (hh : 0 ≤ h) (u v : graph W) :
    ‖scalarMap W u‖ * ‖scalarMap W v‖ + h * ‖gradientMap W u‖ * ‖gradientMap W v‖ ≤
      stepSize W h u * stepSize W h v := by
  have hs := stepSize_sq W hh u
  have ht := stepSize_sq W hh v
  apply (sq_le_sq₀ (by positivity) (mul_nonneg (stepSize_nonneg W h u) (stepSize_nonneg W h v))).mp
  rw [mul_pow, hs, ht]
  nlinarith [mul_nonneg hh (sq_nonneg
    (‖scalarMap W u‖ * ‖gradientMap W v‖ - ‖scalarMap W v‖ * ‖gradientMap W u‖))]

theorem stepSize_resolvent_le (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    stepSize W h (neumannStepLift W h hh f) ≤ ‖f‖ :=
  InnerDomain.neumannStep_scaled_norm_le W h hh f

end HotSpots.WeightedSobolev
