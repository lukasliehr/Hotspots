import HotSpots.Heat.Semigroup.OrderL2L1
import HotSpots.Heat.Semigroup.CylinderMixedHeatOrder

/-! L1 contraction for the constructed Neumann and mixed cylinder heat
operators on every L2 input. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.WeightedSobolev

theorem neumannHeat_integral_norm_le {d : ℕ} {K : Set (Space d)} (W : Weight K) (hd : 0 < d)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (t : ℝ≥0) (f : ScalarL2 W) :
    (∫ x, ‖neumannHeat W hd ho hb hc hn t f x‖ ∂W.measure) ≤ ∫ x, ‖f x‖ ∂W.measure := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  apply OrderL2.integral_norm_le (neumannHeat W hd ho hb hc hn t)
    (neumannHeat_nonnegative W hd ho hb hc hn t) (neumannHeat_symmetric W hd ho hb hc hn t)
  rw [neumannHeat_one W hd ho hb hc hn t]
  exact (FiniteMean.oneL2_ae W.measure).mono fun _ hx => hx.le

end HotSpots.WeightedSobolev

namespace HotSpots.Cylinder

open WeightedSobolev

theorem mixedHeat_symmetric {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B)) (t : ℝ≥0) :
    (mixedHeat hA ho hb hc hn W t).IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  unfold mixedHeat
  apply Variational.heatOperator_selfAdjoint (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)

theorem mixedHeat_integral_norm_le {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))
    (t : ℝ≥0) (f : ScalarL2 W) :
    (∫ x, ‖mixedHeat hA ho hb hc hn W t f x‖ ∂W.measure) ≤ ∫ x, ‖f x‖ ∂W.measure := by
  let : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb).measure_lt_top (μ := volume)⟩
  exact OrderL2.integral_norm_le (mixedHeat hA ho hb hc hn W t)
    (mixedHeat_nonnegative hA ho hb hc hn W t) (mixedHeat_symmetric hA ho hb hc hn W t)
    ((mixedHeat_one_bounds hA ho hb hc hn W t).mono fun _ hx => hx.2) f

end HotSpots.Cylinder
