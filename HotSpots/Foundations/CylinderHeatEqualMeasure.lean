import HotSpots.Foundations.WeightedEqualMeasure
import HotSpots.Foundations.CylinderMixedWeightChange
import HotSpots.Foundations.CylinderMixedHeatOrder

/-! The actual cylinder heat is unchanged when density representatives define the same measure. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W V : Weight (domain A B)) (he : W.measure = V.measure)

include he in
theorem mixedStep_equalMeasure (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) :
    W.changeL2 V (mixedStep hA ho hb hc hn W s hs f) =
      mixedStep hA ho hb hc hn V s hs (W.changeL2 V f) := by
  have hu : changeMixedWeight hA ho hb hc hn W V (mixedStepLift hA ho hb hc hn W s hs f) =
      mixedStepLift hA ho hb hc hn V s hs (W.changeL2 V f) := by
    apply mixedStep_unique
    intro v
    let z := (changeMixedWeight hA ho hb hc hn W V).symm v
    have hv : changeMixedWeight hA ho hb hc hn W V z = v :=
      (changeMixedWeight hA ho hb hc hn W V).apply_symm_apply v
    have hh : inner ℝ
        (scalarMap V (changeMixedWeight hA ho hb hc hn W V (mixedStepLift hA ho hb hc hn W s hs f)).val)
        (scalarMap V (changeMixedWeight hA ho hb hc hn W V z).val) +
        s * energy V (changeMixedWeight hA ho hb hc hn W V (mixedStepLift hA ho hb hc hn W s hs f)).val
          (changeMixedWeight hA ho hb hc hn W V z).val =
        inner ℝ (W.changeL2 V f) (scalarMap V (changeMixedWeight hA ho hb hc hn W V z).val) := by
      simp only [changeMixedWeight_apply, changeWeight_scalar,
        W.changeL2_inner_of_measure_eq V he, changeWeight_energy_of_measure_eq W V he]
      exact mixedStep_variational hA ho hb hc hn W s hs f z
    exact hv ▸ hh
  have hh := congrArg (fun u => scalarMap V u.val) hu
  simp only [changeMixedWeight_apply, changeWeight_scalar] at hh
  exact hh

include he in
theorem mixedStep_equalMeasure_iterate (s : ℝ) (hs : 0 < s) (k : ℕ) (f : ScalarL2 W) :
    W.changeL2 V ((mixedStep hA ho hb hc hn W s hs)^[k] f) =
      (mixedStep hA ho hb hc hn V s hs)^[k] (W.changeL2 V f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', mixedStep_equalMeasure hA ho hb hc hn W V he,
      ih, Function.iterate_succ_apply']

include he in
theorem mixedHeat_equalMeasure (t : ℝ≥0) (f : ScalarL2 W) :
    W.changeL2 V (mixedHeat hA ho hb hc hn W t f) =
      mixedHeat hA ho hb hc hn V t (W.changeL2 V f) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simp only [mixedHeat_zero, ContinuousLinearMap.id_apply]
  · have hleft := ((W.changeL2 V).continuous.tendsto _).comp
      (mixedHeat_euler_tendsto hA ho hb hc hn W t ht f)
    have hright := mixedHeat_euler_tendsto hA ho hb hc hn V t ht (W.changeL2 V f)
    apply tendsto_nhds_unique hleft
    apply hright.congr'
    exact Eventually.of_forall fun k =>
      (mixedStep_equalMeasure_iterate hA ho hb hc hn W V he
        ((t : ℝ) / (k + 1)) (div_pos ht (by positivity)) (k + 1) f).symm

end HotSpots.Cylinder
