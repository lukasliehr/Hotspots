import HotSpots.Sobolev.Calculus.WeightedTruncation

/-! Exact sign identities for negative-part testing in the weighted graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.OrderL2

theorem inner_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) : 0 ≤ inner ℝ f g := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hf, hg] with x hx hy
  change (0 : ℝ) ≤ inner ℝ (f x) (g x)
  simpa only [RCLike.inner_apply, conj_trivial] using mul_nonneg hy hx

end HotSpots.OrderL2

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

theorem negativePart_nonneg (u : graph W) :
    ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W (negativePart W ho hb hc hn u) x := by
  filter_upwards [negativePart_scalar W ho hb hc hn u] with x hx
  rw [hx]
  exact le_max_right _ _

theorem negativePart_energy (u : graph W) :
    energy W u (negativePart W ho hb hc hn u) =
      -energy W (negativePart W ho hb hc hn u) (negativePart W ho hb hc hn u) := by
  rw [energy_integral, energy_integral, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [negativePart_gradient W ho hb hc hn u] with x hx
  rw [hx]
  split_ifs <;> simp

theorem negativePart_inner (u : graph W) :
    inner ℝ (scalarMap W u) (scalarMap W (negativePart W ho hb hc hn u)) =
      -‖scalarMap W (negativePart W ho hb hc hn u)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (x := scalarMap W (negativePart W ho hb hc hn u)),
    L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [negativePart_scalar W ho hb hc hn u] with x hx
  rw [hx]
  simp only [RCLike.inner_apply, conj_trivial]
  by_cases hneg : scalarMap W u x < 0
  · rw [max_eq_left (neg_pos.mpr hneg).le]
    ring
  · rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt hneg))]
    ring

theorem nonneg_of_negativePart_zero (u : graph W)
    (hu : scalarMap W (negativePart W ho hb hc hn u) = 0) :
    ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W u x := by
  have hz : scalarMap W (negativePart W ho hb hc hn u) =ᵐ[W.measure] fun _ => 0 := by
    rw [hu]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [negativePart_scalar W ho hb hc hn u, hz] with x hx hzero
  have hm : max (-scalarMap W u x) 0 = 0 := hx.symm.trans hzero
  have hle := (le_max_left (-scalarMap W u x) 0).trans_eq hm
  linarith

end HotSpots.WeightedSobolev
