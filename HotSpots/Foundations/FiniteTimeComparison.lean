import HotSpots.Foundations.GraphEvolutionComparison

/-! Positive-part comparison on a finite time interval, with an L2 initial
limit. The differential inequalities are needed only up to that time. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.OrderL2

theorem nonpositive_on_of_derivative_and_initial {F : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t, t ∈ Ioc 0 T → DifferentiableAt ℝ F t)
    (hder : ∀ t, t ∈ Ioc 0 T → deriv F t ≤ 0)
    (hi : Tendsto F (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : t ∈ Ioc 0 T) : F t ≤ 0 := by
  have ha : AntitoneOn F (Ioc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 T)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    · exact fun r hr => (hd r (interior_subset hr)).differentiableWithinAt
    · exact fun r hr => hder r (interior_subset hr)
  apply ge_of_tendsto hi
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds ht.1)] with r hr hrt
  exact ha ⟨hr, hrt.le.trans ht.2⟩ ht hrt.le

theorem evolution_nonpositive_on {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q q' : ℝ → Lp ℝ 2 μ} {q₀ : Lp ℝ 2 μ}
    {T : ℝ}
    (hd : ∀ t, t ∈ Ioc 0 T → HasDerivAt q (q' t) t)
    (he : ∀ t, t ∈ Ioc 0 T → inner ℝ (Lp.posPart (q t)) (q' t) ≤ 0)
    (hi : Tendsto q (𝓝[>] 0) (𝓝 q₀)) (h₀ : ∀ᵐ x ∂μ, q₀ x ≤ 0)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : ∀ᵐ x ∂μ, q t x ≤ 0 := by
  have hp0 : Lp.posPart q₀ = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart q₀, h₀, Lp.coeFn_zero ℝ 2 μ] with x hx h0 hz
    simp only [hx, max_eq_right h0, hz, Pi.zero_apply]
  have hh : posPartSquare (q t) ≤ 0 := by
    apply nonpositive_on_of_derivative_and_initial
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

theorem graph_evolution_nonpositive_on (S : Submodule ℝ (graph W))
    (q : ℝ → graph W) (q' : ℝ → ScalarL2 W) (q₀ : ScalarL2 W)
    {T : ℝ}
    (hd : ∀ t, t ∈ Ioc 0 T → HasDerivAt (fun r => scalarMap W (q r)) (q' t) t)
    (hboundary : ∀ t, t ∈ Ioc 0 T → positivePart W ho hb hc hn (q t) ∈ S)
    (hweak : ∀ t, t ∈ Ioc 0 T → ∀ v : S,
      (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x) →
      inner ℝ (q' t) (scalarMap W v.val) + energy W (q t) v.val ≤ 0)
    (hi : Tendsto (fun t => scalarMap W (q t)) (𝓝[>] 0) (𝓝 q₀))
    (h₀ : ∀ᵐ x ∂W.measure, q₀ x ≤ 0) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∀ᵐ x ∂W.measure, scalarMap W (q t) x ≤ 0 := by
  apply OrderL2.evolution_nonpositive_on hd _ hi h₀ ht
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
