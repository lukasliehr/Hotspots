import HotSpots.Sobolev.Calculus.WeightedTruncation

/-! Absolute value preserves the actual scalar norm and gradient energy. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

theorem absolute_nonneg (u : graph W) :
    ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W (absolute W ho hb hc hn u) x := by
  filter_upwards [absolute_scalar W ho hb hc hn u] with x hx
  rw [hx]
  exact abs_nonneg _

theorem absolute_scalar_norm_sq (u : graph W) :
    ‖scalarMap W (absolute W ho hb hc hn u)‖ ^ 2 = ‖scalarMap W u‖ ^ 2 := by
  rw [BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [absolute_scalar W ho hb hc hn u] with x hx
  rw [hx, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]

theorem absolute_energy (u : graph W) :
    energy W (absolute W ho hb hc hn u) (absolute W ho hb hc hn u) = energy W u u := by
  rw [energy_integral, energy_integral]
  apply integral_congr_ae
  filter_upwards [absolute_gradient W ho hb hc hn u,
    W.ae_iff.mpr ((hasH1Gradient W u).abs_gradient_norm ho hb hc hn)] with x hx hnorm
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hnorm]

end HotSpots.WeightedSobolev
