import HotSpots.Heat.Ultracontractivity.CylinderHeatOneTwo
import HotSpots.Heat.Ultracontractivity.L2IntegralDualBound

/-! Essential supremum smoothing for both constructed heat flows, by L2 self-adjointness. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped NNReal ENNReal

namespace HotSpots.OrderL2

theorem eLpNorm_top_of_ae_norm_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℝ 2 μ) (C : ℝ) (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ C) :
    eLpNorm v (⊤ : ENNReal) μ ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound h

theorem memLp_top_of_ae_norm_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℝ 2 μ) (C : ℝ) (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ C) : MemLp v (⊤ : ENNReal) μ :=
  ⟨Lp.aestronglyMeasurable v, (eLpNorm_top_of_ae_norm_bound v C h).trans_lt ENNReal.ofReal_lt_top⟩

end HotSpots.OrderL2

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) [IsFiniteMeasure (volume.restrict K)]
variable (hd : 0 < d) (hK : volume.restrict K ≠ 0)
  (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
  {a : Space d} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
  (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
  (t : ℝ≥0) (ht : 0 < t) (g : ScalarL2 (W.normalize hK))

include hr hrR hinner houter ht in
theorem neumannHeat_two_infinity :
    ∀ᵐ x ∂(W.normalize hK).measure, ‖neumannHeat (W.normalize hK) hd ho hb hc hn t g x‖ ≤
      ConvexDomain.heatSmoothingConstant W r R * Real.exp (t : ℝ) * (t : ℝ) ^ (-(d : ℝ) / 4) * ‖g‖ :=
  OrderL2.symmetric_two_infinity (neumannHeat (W.normalize hK) hd ho hb hc hn t)
    (neumannHeat_symmetric (W.normalize hK) hd ho hb hc hn t) _
    (neumannHeat_one_two W hd hK ho hb hc hn hr hrR hinner houter t ht) g

include hr hrR hinner houter ht in
theorem neumannHeat_two_infinity_eLpNorm :
    eLpNorm (neumannHeat (W.normalize hK) hd ho hb hc hn t g) (⊤ : ENNReal) (W.normalize hK).measure ≤
      ENNReal.ofReal (ConvexDomain.heatSmoothingConstant W r R * Real.exp (t : ℝ) *
        (t : ℝ) ^ (-(d : ℝ) / 4) * ‖g‖) :=
  OrderL2.eLpNorm_top_of_ae_norm_bound _ _
    (neumannHeat_two_infinity W hd hK ho hb hc hn hr hrR hinner houter t ht g)

include hr hrR hinner houter ht in
theorem neumannHeat_smoothing_memLp_top :
    MemLp (neumannHeat (W.normalize hK) hd ho hb hc hn t g) (⊤ : ENNReal) (W.normalize hK).measure :=
  OrderL2.memLp_top_of_ae_norm_bound _ _
    (neumannHeat_two_infinity W hd hK ho hb hc hn hr hrR hinner houter t ht g)

end HotSpots.WeightedSobolev

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B)) [IsFiniteMeasure (volume.restrict (domain A B))]
  (hK : volume.restrict (domain A B) ≠ 0)
  {a : Space (n + 1)} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
  (hinner : ball a r ⊆ domain A B) (houter : closure (domain A B) ⊆ closedBall a R)
  (t : ℝ≥0) (ht : 0 < t) (g : ScalarL2 (W.normalize hK))

include hr hrR hinner houter ht in
theorem mixedHeat_two_infinity :
    ∀ᵐ x ∂(W.normalize hK).measure, ‖mixedHeat hA ho hb hc hn (W.normalize hK) t g x‖ ≤
      ConvexDomain.heatSmoothingConstant W r R * Real.exp (t : ℝ) *
        (t : ℝ) ^ (-((n + 1 : ℕ) : ℝ) / 4) * ‖g‖ :=
  OrderL2.symmetric_two_infinity (mixedHeat hA ho hb hc hn (W.normalize hK) t)
    (mixedHeat_symmetric hA ho hb hc hn (W.normalize hK) t) _
    (mixedHeat_one_two hA ho hb hc hn W hK hr hrR hinner houter t ht) g

include hr hrR hinner houter ht in
theorem mixedHeat_two_infinity_eLpNorm :
    eLpNorm (mixedHeat hA ho hb hc hn (W.normalize hK) t g) (⊤ : ENNReal) (W.normalize hK).measure ≤
      ENNReal.ofReal (ConvexDomain.heatSmoothingConstant W r R * Real.exp (t : ℝ) *
        (t : ℝ) ^ (-((n + 1 : ℕ) : ℝ) / 4) * ‖g‖) :=
  OrderL2.eLpNorm_top_of_ae_norm_bound _ _
    (mixedHeat_two_infinity hA ho hb hc hn W hK hr hrR hinner houter t ht g)

include hr hrR hinner houter ht in
theorem mixedHeat_smoothing_memLp_top :
    MemLp (mixedHeat hA ho hb hc hn (W.normalize hK) t g) (⊤ : ENNReal) (W.normalize hK).measure :=
  OrderL2.memLp_top_of_ae_norm_bound _ _
    (mixedHeat_two_infinity hA ho hb hc hn W hK hr hrR hinner houter t ht g)

end HotSpots.Cylinder
