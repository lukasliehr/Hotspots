import HotSpots.Heat.Ultracontractivity.ConvexHeatOneTwo

/-! The same explicit smoothing bound for the actual mixed cylinder form. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped NNReal

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B)) [IsFiniteMeasure (volume.restrict (domain A B))]

theorem mixed_nash_for_heat (hK : volume.restrict (domain A B) ≠ 0)
    {a : Space (n + 1)} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ domain A B) (houter : closure (domain A B) ⊆ closedBall a R)
    (u : mixedSpace hA ho hb hc hn (W.normalize hK)) :
    (‖mixedInclusion hA ho hb hc hn (W.normalize hK) u‖ ^ 2) ^ (1 + 2 / ((n + 1 : ℕ) : ℝ)) ≤
      ConvexDomain.nashConstant W r R *
        (Variational.energy (V := mixedSpace hA ho hb hc hn (W.normalize hK))
          (H := ScalarL2 (W.normalize hK)) (mixedInclusion hA ho hb hc hn (W.normalize hK)) u u +
          ‖mixedInclusion hA ho hb hc hn (W.normalize hK) u‖ ^ 2) *
        (∫ x, ‖mixedInclusion hA ho hb hc hn (W.normalize hK) u x‖ ∂(W.normalize hK).measure) ^
          (2 * (2 / ((n + 1 : ℕ) : ℝ))) := by
  exact ConvexDomain.subspace_nash_for_heat W (Nat.succ_pos n) hK
    (domain_open ho) (domain_convex hc) hr hrR hinner houter
    (mixedSpace hA ho hb hc hn (W.normalize hK)) u

theorem mixedHeat_one_two (hK : volume.restrict (domain A B) ≠ 0)
    {a : Space (n + 1)} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ domain A B) (houter : closure (domain A B) ⊆ closedBall a R)
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 (W.normalize hK)) :
    ‖mixedHeat hA ho hb hc hn (W.normalize hK) t f‖ ≤
      ConvexDomain.heatSmoothingConstant W r R * Real.exp (t : ℝ) *
        (t : ℝ) ^ (-((n + 1 : ℕ) : ℝ) / 4) * ∫ x, ‖f x‖ ∂(W.normalize hK).measure := by
  have hd : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have h : ‖mixedHeat hA ho hb hc hn (W.normalize hK) t f‖ ≤
      (ConvexDomain.nashConstant W r R / (2 * (2 / ((n + 1 : ℕ) : ℝ)))) ^
          (1 / (2 * (2 / ((n + 1 : ℕ) : ℝ)))) * Real.exp (t : ℝ) *
        (t : ℝ) ^ (-1 / (2 * (2 / ((n + 1 : ℕ) : ℝ)))) *
          ∫ x, ‖f x‖ ∂(W.normalize hK).measure := by
    unfold mixedHeat
    apply Variational.heat_one_two_of_nash
      (V := mixedSpace hA ho hb hc hn (W.normalize hK)) (μ := (W.normalize hK).measure)
    · exact mixed_inclusion_injective hA ho hb hc hn (W.normalize hK)
    · positivity
    · exact ConvexDomain.nashConstant_pos W hK hr hrR
    · exact mixed_nash_for_heat hA ho hb hc hn W hK hr hrR hinner houter
    · exact mixedHeat_integral_norm_le hA ho hb hc hn (W.normalize hK)
    · exact ht
  rw [Nash.dimension_heat_factor hd] at h
  exact h

end HotSpots.Cylinder
