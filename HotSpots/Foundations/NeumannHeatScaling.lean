import HotSpots.Foundations.NeumannHeatOrder
import HotSpots.Foundations.WeightedStepGeometry
import HotSpots.Foundations.WeightNormalization

/-! Positive constant scaling of the measure preserves the actual
Neumann heat under the canonical change of L2 representatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.BoundedWeight
variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : BoundedWeight μ)
  (c : ℝ≥0) (hc : 0 < c)

theorem changeL2_scale_inner (f g : Lp E 2 W.measure) :
    inner ℝ (W.changeL2 (W.scale c hc) f) (W.changeL2 (W.scale c hc) g) =
      (c : ℝ) * inner ℝ f g := by
  rw [changeL2_inner, integral_scale, L2.inner_def]
  rfl

end HotSpots.BoundedWeight

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (c : ℝ≥0) (hc : 0 < c)
local notation "V" => W.scale c hc

theorem changeWeight_scale_energy (u v : graph W) :
    energy V (changeWeight W V u) (changeWeight W V v) = (c : ℝ) * energy W u v := by
  rw [energy, changeWeight_gradient, changeWeight_gradient]
  exact W.changeL2_scale_inner c hc _ _

theorem neumannStep_scale (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) :
    W.changeL2 V (neumannStep W s hs f) = neumannStep V s hs (W.changeL2 V f) := by
  have hu : changeWeight W V (neumannStepLift W s hs f) =
      neumannStepLift V s hs (W.changeL2 V f) := by
    apply neumannStep_unique
    intro v
    let w := changeWeight V W v
    have hw : changeWeight W V w = v := changeWeight_inverse V W v
    rw [← hw, changeWeight_scalar, changeWeight_scalar, W.changeL2_scale_inner c hc,
      changeWeight_scale_energy W c hc, W.changeL2_scale_inner c hc]
    have h := neumannStep_variational W s hs f w
    nlinarith [congrArg (fun r : ℝ => (c : ℝ) * r) h]
  have h := congrArg (scalarMap V) hu
  simpa only [changeWeight_scalar, neumannStepLift_scalar] using h

theorem neumannStep_scale_iterate (s : ℝ) (hs : 0 < s) (n : ℕ) (f : ScalarL2 W) :
    W.changeL2 V ((neumannStep W s hs)^[n] f) =
      (neumannStep V s hs)^[n] (W.changeL2 V f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', neumannStep_scale, ih, Function.iterate_succ_apply']

theorem neumannHeat_scale (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hconvex : Convex ℝ D) (hn : D.Nonempty) (t : ℝ≥0) (f : ScalarL2 W) :
    W.changeL2 V (neumannHeat W hd ho hb hconvex hn t f) =
      neumannHeat V hd ho hb hconvex hn t (W.changeL2 V f) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simp only [neumannHeat_zero, ContinuousLinearMap.id_apply]
  · have hleft := ((W.changeL2 V).continuous.tendsto _).comp
      (neumannHeat_euler_tendsto W hd ho hb hconvex hn t ht f)
    have hright := neumannHeat_euler_tendsto V hd ho hb hconvex hn t ht (W.changeL2 V f)
    apply tendsto_nhds_unique hleft
    apply hright.congr'
    exact Eventually.of_forall fun n =>
      (neumannStep_scale_iterate W c hc ((t : ℝ) / (n + 1)) (div_pos ht (by positivity)) (n + 1) f).symm

theorem neumannHeat_normalize [IsFiniteMeasure (volume.restrict D)]
    (hD : volume.restrict D ≠ 0) (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hconvex : Convex ℝ D) (hn : D.Nonempty) (t : ℝ≥0) (f : ScalarL2 W) :
    W.changeL2 (W.normalize hD) (neumannHeat W hd ho hb hconvex hn t f) =
      neumannHeat (W.normalize hD) hd ho hb hconvex hn t (W.changeL2 (W.normalize hD) f) :=
  neumannHeat_scale W _ _ hd ho hb hconvex hn t f

end HotSpots.WeightedSobolev
