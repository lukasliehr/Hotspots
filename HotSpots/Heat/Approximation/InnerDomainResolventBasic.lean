import HotSpots.Heat.Approximation.InnerDomainGraphLimit
import HotSpots.Heat.Semigroup.NeumannStepOrder

/-! Self-testing bounds and exact full-domain test identities for the actual
resolvent on an inner domain, with separate L2 zero extensions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.InnerDomain
open WeightedSobolev

variable {d : ℕ} {D U : Set (Space d)} (W : Weight D) (V : Weight U)
  (hU : MeasurableSet U) (hmeasure : V.measure = W.measure.restrict U)

theorem restrict_graph_scalar (hUD : U ⊆ D) (k : graph W) :
    L2Restriction.restrict hmeasure (scalarMap W k) = scalarMap V (restrictTo W V hUD k) :=
  L2Restriction.restrict_eq_of_ae hmeasure _ _ (restrictTo_scalar W V hUD k)

theorem restrict_graph_gradient (hUD : U ⊆ D) (k : graph W) :
    L2Restriction.restrict hmeasure (gradientMap W k) = gradientMap V (restrictTo W V hUD k) :=
  L2Restriction.restrict_eq_of_ae hmeasure _ _ (restrictTo_gradient W V hUD k)

theorem zeroAmbient_graph_pairing (hUD : U ⊆ D) (u : graph V) (k : graph W)
    (h : ℝ) (hh : 0 < h) :
    inner ℝ (ambientScale W (Real.sqrt h) (zeroAmbient W V hU hmeasure u.val))
      (ambientScale W (Real.sqrt h) k.val) =
        inner ℝ (scalarMap V u) (scalarMap V (restrictTo W V hUD k)) +
          h * energy V u (restrictTo W V hUD k) := by
  rw [ambientScale_inner, Real.sq_sqrt hh.le]
  change inner ℝ (L2Restriction.extend hU hmeasure (scalarMap V u)) (scalarMap W k) +
    h * inner ℝ (L2Restriction.extend hU hmeasure (gradientMap V u)) (gradientMap W k) = _
  rw [L2Restriction.extend_inner_restrict hU hmeasure (scalarMap V u) (scalarMap W k),
    L2Restriction.extend_inner_restrict hU hmeasure (gradientMap V u) (gradientMap W k)]
  exact congrArg₂ (fun a b : ℝ => a + h * b)
    (congrArg (fun q => inner ℝ (scalarMap V u) q) (restrict_graph_scalar W V hmeasure hUD k))
    (congrArg (fun q => inner ℝ (gradientMap V u) q) (restrict_graph_gradient W V hmeasure hUD k))

def innerStep (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) : graph V :=
  neumannStepLift V h hh (L2Restriction.restrict hmeasure f)

def zeroStep (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) : Ambient W :=
  zeroAmbient W V hU hmeasure (innerStep W V hmeasure h hh f).val

theorem zeroStep_variational (hUD : U ⊆ D) (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) (k : graph W) :
    inner ℝ (ambientScale W (Real.sqrt h) (zeroStep W V hU hmeasure h hh f))
      (ambientScale W (Real.sqrt h) k.val) = ∫ x, inner ℝ (f x) (scalarMap W k x) ∂V.measure := by
  rw [zeroStep, zeroAmbient_graph_pairing W V hU hmeasure hUD _ k h hh]
  rw [innerStep, neumannStep_variational]
  rw [← restrict_graph_scalar W V hmeasure hUD, L2Restriction.inner_restrict]

theorem neumannStep_scaled_square (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    ‖ambientScale W (Real.sqrt h) (neumannStepLift W h hh f).val‖ ^ 2 =
      inner ℝ f (scalarMap W (neumannStepLift W h hh f)) := by
  rw [ambientScale_norm_sq, Real.sq_sqrt hh.le]
  change ‖scalarMap W (neumannStepLift W h hh f)‖ ^ 2 +
    h * ‖gradientMap W (neumannStepLift W h hh f)‖ ^ 2 = _
  have he := neumannStep_variational W h hh f (neumannStepLift W h hh f)
  simpa only [energy, real_inner_self_eq_norm_sq] using he

theorem neumannStep_scaled_norm_le (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    ‖ambientScale W (Real.sqrt h) (neumannStepLift W h hh f).val‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [neumannStep_scaled_square]
  calc
    inner ℝ f (scalarMap W (neumannStepLift W h hh f)) ≤
        ‖f‖ * ‖scalarMap W (neumannStepLift W h hh f)‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_left (neumannStep_norm_le W h hh f) (norm_nonneg _)
    _ = _ := (pow_two _).symm

theorem zeroStep_scaled_square (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    ‖ambientScale W (Real.sqrt h) (zeroStep W V hU hmeasure h hh f)‖ ^ 2 =
      inner ℝ (zeroStep W V hU hmeasure h hh f).fst f := by
  rw [ambientScale_norm_sq, Real.sq_sqrt hh.le, zeroStep,
    zeroAmbient_fst_norm, zeroAmbient_snd_norm]
  change ‖scalarMap V (innerStep W V hmeasure h hh f)‖ ^ 2 +
    h * ‖gradientMap V (innerStep W V hmeasure h hh f)‖ ^ 2 =
      inner ℝ (L2Restriction.extend hU hmeasure (scalarMap V (innerStep W V hmeasure h hh f))) f
  rw [L2Restriction.extend_inner_restrict, real_inner_comm]
  have he := neumannStep_variational V h hh (L2Restriction.restrict hmeasure f)
    (innerStep W V hmeasure h hh f)
  simpa only [innerStep, energy, real_inner_self_eq_norm_sq] using he

theorem zeroStep_scaled_norm_le (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    ‖ambientScale W (Real.sqrt h) (zeroStep W V hU hmeasure h hh f)‖ ≤ ‖f‖ := by
  have he : ‖ambientScale W (Real.sqrt h) (zeroStep W V hU hmeasure h hh f)‖ =
      ‖ambientScale V (Real.sqrt h) (innerStep W V hmeasure h hh f).val‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [ambientScale_norm_sq, ambientScale_norm_sq, zeroStep,
      zeroAmbient_fst_norm, zeroAmbient_snd_norm]
  rw [he]
  exact (neumannStep_scaled_norm_le V h hh (L2Restriction.restrict hmeasure f)).trans
    (L2Restriction.restrict_norm_le hmeasure f)

end HotSpots.InnerDomain
