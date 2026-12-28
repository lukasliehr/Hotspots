import HotSpots.Heat.Ultracontractivity.FormNashHeat
import HotSpots.Heat.Semigroup.HeatL1

/-! The explicit L1-to-L2 bound for the constructed convex Neumann heat operator. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped NNReal

namespace HotSpots.Nash

theorem square_rpow (x p : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ p = x ^ (2 * p) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  norm_num

theorem dimension_heat_factor {d : ℝ} (hd : 0 < d) (C t : ℝ) :
    (C / (2 * (2 / d))) ^ (1 / (2 * (2 / d))) * Real.exp t * t ^ (-1 / (2 * (2 / d))) =
      (d * C / 4) ^ (d / 4) * Real.exp t * t ^ (-d / 4) := by
  have h1 : C / (2 * (2 / d)) = d * C / 4 := by field_simp; ring
  have h2 : 1 / (2 * (2 / d)) = d / 4 := by field_simp; norm_num
  have h3 : -1 / (2 * (2 / d)) = -d / 4 := by field_simp; norm_num
  rw [h1, h2, h3]

end HotSpots.Nash

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}
variable (W : WeightedSobolev.Weight K) [IsFiniteMeasure (volume.restrict K)]

def heatSmoothingConstant (r R : ℝ) : ℝ :=
  ((d : ℝ) * nashConstant W r R / 4) ^ ((d : ℝ) / 4)

theorem heatSmoothingConstant_pos (hd : 0 < d) (hK : volume.restrict K ≠ 0) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) : 0 < heatSmoothingConstant W r R := by
  have hC := nashConstant_pos W hK hr hrR
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  exact Real.rpow_pos_of_pos (by positivity) _

theorem graph_nash_for_heat (hd : 0 < d) (hK : volume.restrict K ≠ 0)
    (ho : IsOpen K) (hc : Convex ℝ K) {a : Space d} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hinner : ball a r ⊆ K)
    (houter : closure K ⊆ closedBall a R) (u : WeightedSobolev.graph (W.normalize hK)) :
    (‖WeightedSobolev.scalarMap (W.normalize hK) u‖ ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
      nashConstant W r R *
        (WeightedSobolev.energy (W.normalize hK) u u + ‖WeightedSobolev.scalarMap (W.normalize hK) u‖ ^ 2) *
          (∫ x, ‖WeightedSobolev.scalarMap (W.normalize hK) u x‖ ∂(W.normalize hK).measure) ^ (2 * (2 / (d : ℝ))) := by
  have h := nash_squared W hd hK ho hc hr hrR hinner houter u
  rw [Nash.square_rpow _ _ (integral_nonneg (fun x => norm_nonneg _))] at h
  exact h

theorem subspace_nash_for_heat (hd : 0 < d) (hK : volume.restrict K ≠ 0)
    (ho : IsOpen K) (hc : Convex ℝ K) {a : Space d} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hinner : ball a r ⊆ K)
    (houter : closure K ⊆ closedBall a R)
    (S : Submodule ℝ (WeightedSobolev.graph (W.normalize hK))) (u : S) :
    (‖WeightedSobolev.subspaceScalarMap (W.normalize hK) S u‖ ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
      nashConstant W r R *
        (Variational.energy (V := S) (H := WeightedSobolev.ScalarL2 (W.normalize hK))
          (WeightedSobolev.subspaceScalarMap (W.normalize hK) S) u u +
          ‖WeightedSobolev.subspaceScalarMap (W.normalize hK) S u‖ ^ 2) *
        (∫ x, ‖WeightedSobolev.subspaceScalarMap (W.normalize hK) S u x‖ ∂(W.normalize hK).measure) ^
          (2 * (2 / (d : ℝ))) := by
  have h := graph_nash_for_heat W hd hK ho hc hr hrR hinner houter u.val
  rw [← WeightedSobolev.subspace_variational_energy (W.normalize hK) S u u] at h
  exact h

end HotSpots.ConvexDomain

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) [IsFiniteMeasure (volume.restrict K)]

theorem neumannHeat_one_two (hd : 0 < d) (hK : volume.restrict K ≠ 0)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    {a : Space d} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 (W.normalize hK)) :
    ‖neumannHeat (W.normalize hK) hd ho hb hc hn t f‖ ≤
      ConvexDomain.heatSmoothingConstant W r R * Real.exp (t : ℝ) * (t : ℝ) ^ (-(d : ℝ) / 4) *
        ∫ x, ‖f x‖ ∂(W.normalize hK).measure := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN (u : graph (W.normalize hK)) :
      (‖scalarMap (W.normalize hK) u‖ ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
        ConvexDomain.nashConstant W r R *
          (Variational.energy (scalarMap (W.normalize hK)) u u + ‖scalarMap (W.normalize hK) u‖ ^ 2) *
            (∫ x, ‖scalarMap (W.normalize hK) u x‖ ∂(W.normalize hK).measure) ^ (2 * (2 / (d : ℝ))) := by
    rw [variational_energy]
    exact ConvexDomain.graph_nash_for_heat W hd hK ho hc hr hrR hinner houter u
  have h := Variational.heat_one_two_of_nash
    (V := graph (W.normalize hK)) (μ := (W.normalize hK).measure)
    (scalarMap (W.normalize hK)) (convexSpectrum (W.normalize hK) hd ho hb hc hn)
    (scalarMap_norm_le_one (W.normalize hK)) (scalarMap_injective (W.normalize hK) ho)
    (by positivity : 0 < 2 / (d : ℝ)) (ConvexDomain.nashConstant_pos W hK hr hrR) hN
    (neumannHeat_integral_norm_le (W.normalize hK) hd ho hb hc hn) t ht f
  rw [Nash.dimension_heat_factor hd'] at h
  exact h

end HotSpots.WeightedSobolev
