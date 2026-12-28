import HotSpots.Heat.Approximation.ChangedStepResolvent

/-! Every power remains uniformly bounded after transport to the base L2 norm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W V : Weight D)

theorem changedStep_iterate (h : ℝ) (hh : 0 < h) (N : ℕ) (f : ScalarL2 W) :
    (changedStep W V h hh)^[N] f =
      V.changeL2 W ((neumannStep V h hh)^[N] (W.changeL2 V f)) := by
  induction N with
  | zero => simp only [Function.iterate_zero_apply, BoundedWeight.changeL2_inverse]
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, changedStep_apply,
      BoundedWeight.changeL2_inverse, Function.iterate_succ_apply']

theorem neumannStep_iterate_norm_le (h : ℝ) (hh : 0 < h) (N : ℕ) (f : ScalarL2 W) :
    ‖(neumannStep W h hh)^[N] f‖ ≤ ‖f‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact (neumannStep_norm_le W h hh _).trans ih

/-- The comparison constant does not grow with the number of powers. -/
def weightComparisonConstant (δ : ℝ) : ℝ := Real.sqrt ((1 + δ) / (1 - δ))

theorem changedStep_iterate_bound {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (h : ℝ) (hh : 0 < h) (N : ℕ) (f : ScalarL2 W) :
    ‖(changedStep W V h hh)^[N] f‖ ≤ weightComparisonConstant δ * ‖f‖ := by
  let g := (neumannStep V h hh)^[N] (W.changeL2 V f)
  have hg := neumannStep_iterate_norm_le V h hh N (W.changeL2 V f)
  have hl := (W.changeL2_square_comparison V hδ hclose (V.changeL2 W g)).1
  rw [BoundedWeight.changeL2_inverse] at hl
  have hu := (W.changeL2_square_comparison V hδ hclose f).2
  have hmid : ‖g‖ ^ 2 ≤ ‖W.changeL2 V f‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hg
  rw [changedStep_iterate]
  change ‖V.changeL2 W g‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  nlinarith only [hl, hmid, hu]

theorem changedStep_pow_opNorm {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (h : ℝ) (hh : 0 < h) (N : ℕ) :
    ‖changedStep W V h hh ^ N‖ ≤ weightComparisonConstant δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  simpa only [FunLike.coe_pow_eq_iterate, weightComparisonConstant] using changedStep_iterate_bound W V hδ hsmall hclose h hh N f

theorem changedStep_difference_norm_le {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (h : ℝ) (hh : 0 < h) (f : ScalarL2 W) :
    ‖changedStep W V h hh f - neumannStep W h hh f‖ ≤ (2 * δ / (1 - δ)) * ‖f‖ := by
  have hscalar := scalar_le_stepSize W hh.le
    (changedStepLift W V h hh f - neumannStepLift W h hh f)
  have he : scalarMap W (changedStepLift W V h hh f - neumannStepLift W h hh f) =
      changedStep W V h hh f - neumannStep W h hh f := map_sub (scalarMap W) _ _
  rw [he] at hscalar
  exact hscalar.trans (changedStep_graph_bound W V hδ hsmall hclose h hh f)

theorem changedStep_difference_opNorm {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (h : ℝ) (hh : 0 < h) :
    ‖changedStep W V h hh - neumannStep W h hh‖ ≤ 2 * δ / (1 - δ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact changedStep_difference_norm_le W V hδ hsmall hclose h hh

end HotSpots.WeightedSobolev
