import HotSpots.Foundations.L2OrderEvolution
import HotSpots.Foundations.PositiveGraphEnergy

/-! Positive-part testing for elliptic and parabolic comparison in actual graph
subspaces. Initial order is required only in L2. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.OrderL2

theorem evolution_nonpositive_of_initial {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q q' : ℝ → Lp ℝ 2 μ} {q₀ : Lp ℝ 2 μ}
    (hd : ∀ t, 0 < t → HasDerivAt q (q' t) t)
    (he : ∀ t, 0 < t → inner ℝ (Lp.posPart (q t)) (q' t) ≤ 0)
    (hi : Tendsto q (𝓝[>] 0) (𝓝 q₀)) (h₀ : ∀ᵐ x ∂μ, q₀ x ≤ 0)
    {t : ℝ} (ht : 0 < t) : ∀ᵐ x ∂μ, q t x ≤ 0 := by
  have hp0 : Lp.posPart q₀ = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart q₀, h₀, Lp.coeFn_zero ℝ 2 μ] with x hx h0 hz
    simp only [hx, max_eq_right h0, hz, Pi.zero_apply]
  have hh : posPartSquare (q t) ≤ 0 := by
    apply nonpositive_of_derivative_and_initial
      (fun r hr => (posPartSquare_hasDerivAt (hd r hr)).differentiableAt)
      (fun r hr => by
        rw [(posPartSquare_hasDerivAt (hd r hr)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (he r hr))
      (by simpa only [posPartSquare, Function.comp_def, hp0, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using posPartSquare_continuous.continuousAt.tendsto.comp hi) ht
  have hz : Lp.posPart (q t) = 0 := by
    apply norm_eq_zero.mp
    change ‖Lp.posPart (q t)‖ ^ 2 ≤ 0 at hh
    nlinarith [norm_nonneg (Lp.posPart (q t))]
  have hae := Lp.coeFn_posPart (q t)
  rw [hz] at hae
  filter_upwards [hae, Lp.coeFn_zero ℝ 2 μ] with x hx h0
  rw [h0] at hx
  exact (le_max_left _ _).trans hx.symm.le

end HotSpots.OrderL2

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem nonpositive_of_positivePart_zero (q : graph W)
    (hz : scalarMap W (positivePart W ho hb hc hn q) = 0) :
    ∀ᵐ x ∂W.measure, scalarMap W q x ≤ 0 := by
  have h := positivePart_scalar W ho hb hc hn q
  rw [hz] at h
  filter_upwards [h, Lp.coeFn_zero ℝ 2 W.measure] with x hx h0
  rw [h0] at hx
  exact (le_max_left _ _).trans hx.symm.le

theorem nonpositive_of_resolvent_test (q : graph W) {s : ℝ} (hs : 0 ≤ s)
    (hq : inner ℝ (scalarMap W q) (scalarMap W (positivePart W ho hb hc hn q)) +
      s * energy W q (positivePart W ho hb hc hn q) ≤ 0) :
    ∀ᵐ x ∂W.measure, scalarMap W q x ≤ 0 := by
  rw [positivePart_scalar_pairing, positivePart_energy_pairing] at hq
  apply nonpositive_of_positivePart_zero W ho hb hc hn q
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (scalarMap W (positivePart W ho hb hc hn q)),
    mul_nonneg hs (energy_nonneg W (positivePart W ho hb hc hn q))]

theorem graph_evolution_nonpositive (S : Submodule ℝ (graph W))
    (q : ℝ → graph W) (q' : ℝ → ScalarL2 W) (q₀ : ScalarL2 W)
    (hd : ∀ t, 0 < t → HasDerivAt (fun r => scalarMap W (q r)) (q' t) t)
    (hboundary : ∀ t, 0 < t → positivePart W ho hb hc hn (q t) ∈ S)
    (hweak : ∀ t, 0 < t → ∀ v : S,
      (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x) →
      inner ℝ (q' t) (scalarMap W v.val) + energy W (q t) v.val ≤ 0)
    (hi : Tendsto (fun t => scalarMap W (q t)) (𝓝[>] 0) (𝓝 q₀))
    (h₀ : ∀ᵐ x ∂W.measure, q₀ x ≤ 0) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂W.measure, scalarMap W (q t) x ≤ 0 := by
  apply OrderL2.evolution_nonpositive_of_initial hd _ hi h₀ ht
  intro r hr
  let p := positivePart W ho hb hc hn (q r)
  have hp : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W p x := by
    filter_upwards [positivePart_scalar W ho hb hc hn (q r)] with x hx
    rw [show scalarMap W p x = _ from hx]
    exact le_max_right _ _
  have hw := hweak r hr ⟨p, hboundary r hr⟩ hp
  change inner ℝ (q' r) (scalarMap W p) + energy W (q r) p ≤ 0 at hw
  have he : energy W (q r) p = energy W p p := positivePart_energy_pairing W ho hb hc hn (q r)
  rw [he] at hw
  have hs : scalarMap W p = Lp.posPart (scalarMap W (q r)) := by
    apply Lp.ext
    filter_upwards [positivePart_scalar W ho hb hc hn (q r),
      Lp.coeFn_posPart (scalarMap W (q r))] with x hx hy
    rw [hx, hy]
  rw [← hs, real_inner_comm]
  linarith [energy_nonneg W p]

end HotSpots.WeightedSobolev
