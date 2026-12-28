import HotSpots.Heat.Approximation.RelativeStepComparison

/-! The primed variational resolvent transported to the base weak graph. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W V : Weight D)

def changedStepLift (h : ℝ) (hh : 0 < h) : ScalarL2 W →L[ℝ] graph W :=
  (changeWeight V W).toContinuousLinearMap.comp
    ((neumannStepLift V h hh).comp (W.changeL2 V).toContinuousLinearMap)

def changedStep (h : ℝ) (hh : 0 < h) : ScalarL2 W →L[ℝ] ScalarL2 W :=
  (scalarMap W).comp (changedStepLift W V h hh)

theorem changedStep_apply (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    changedStep W V h hh f = V.changeL2 W (neumannStep V h hh (W.changeL2 V f)) :=
  changeWeight_scalar V W _

theorem changedStepLift_variational (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) (v : graph W) :
    stepPair V h (changeWeight W V (changedStepLift W V h hh f)) (changeWeight W V v) =
      inner ℝ (W.changeL2 V f) (W.changeL2 V (scalarMap W v)) := by
  change stepPair V h (changeWeight W V (changeWeight V W
    (neumannStepLift V h hh (W.changeL2 V f)))) (changeWeight W V v) = _
  rw [changeWeight_inverse]
  exact (neumannStep_variational V h hh (W.changeL2 V f) (changeWeight W V v)).trans
    (congrArg (inner ℝ (W.changeL2 V f)) (changeWeight_scalar W V v))

theorem changedStep_residual (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    let u := neumannStepLift W h hh f
    let e := changedStepLift W V h hh f - u
    stepPair V h (changeWeight W V e) (changeWeight W V e) =
      (inner ℝ (W.changeL2 V f) (W.changeL2 V (scalarMap W e)) - inner ℝ f (scalarMap W e)) -
      (stepPair V h (changeWeight W V u) (changeWeight W V e) - stepPair W h u e) := by
  intro u e
  have hu : stepPair W h u e = inner ℝ f (scalarMap W e) := neumannStep_variational W h hh f e
  have hv := changedStepLift_variational W V h hh f e
  have he : stepPair V h (changeWeight W V e) (changeWeight W V e) =
      stepPair V h (changeWeight W V (changedStepLift W V h hh f)) (changeWeight W V e) -
      stepPair V h (changeWeight W V u) (changeWeight W V e) := by
    conv_lhs => arg 3; change changeWeight W V (changedStepLift W V h hh f - u); rw [map_sub]
    exact stepPair_sub_left V h _ _ _
  rw [he, hv, hu]
  ring

theorem changedStep_graph_bound {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    stepSize W h (changedStepLift W V h hh f - neumannStepLift W h hh f) ≤
      (2 * δ / (1 - δ)) * ‖f‖ := by
  let u := neumannStepLift W h hh f
  let e := changedStepLift W V h hh f - u
  have hr := changedStep_residual W V h hh f
  change stepPair V h (changeWeight W V e) (changeWeight W V e) = _ at hr
  have hf := W.changeL2_inner_error V hδ hclose f (scalarMap W e)
  have hu := changeWeight_stepPair_error W V hδ hclose hh.le u e
  have hlow := (changeWeight_stepSize_comparison W V hδ hclose hh.le e).1
  have hself : stepSize W h u ≤ ‖f‖ := stepSize_resolvent_le W h hh f
  have hscalar := scalar_le_stepSize W hh.le e
  have hbound : (1 - δ) * stepSize W h e ^ 2 ≤ 2 * δ * ‖f‖ * stepSize W h e := by
    rw [← stepPair_self V hh.le] at hlow
    rw [hr] at hlow
    have ha := (abs_sub _ _).trans (add_le_add hf hu)
    have hb := le_abs_self
      ((inner ℝ (W.changeL2 V f) (W.changeL2 V (scalarMap W e)) - inner ℝ f (scalarMap W e)) -
      (stepPair V h (changeWeight W V u) (changeWeight W V e) - stepPair W h u e))
    have hs := mul_le_mul_of_nonneg_left hscalar (mul_nonneg hδ (norm_nonneg f))
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hself hδ) (stepSize_nonneg W h e)
    linarith
  change stepSize W h e ≤ _
  by_cases hz : stepSize W h e = 0
  · rw [hz]
    positivity
  · have hp : 0 < stepSize W h e := lt_of_le_of_ne (stepSize_nonneg W h e) (Ne.symm hz)
    have hdiv : (1 - δ) * stepSize W h e ≤ 2 * δ * ‖f‖ := by
      exact (mul_le_mul_iff_left₀ hp).mp (by nlinarith [hbound])
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
    nlinarith only [hdiv]

end HotSpots.WeightedSobolev
