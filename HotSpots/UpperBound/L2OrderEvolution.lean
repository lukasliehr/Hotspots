import HotSpots.Heat.Semigroup.L2PositivePartSquare
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A positive-part energy inequality on positive times, together with its
proved initial limit, forces order throughout the evolution. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.OrderL2

theorem nonpositive_of_derivative_and_initial {F : ℝ → ℝ}
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ F t)
    (hder : ∀ t, 0 < t → deriv F t ≤ 0)
    (hi : Tendsto F (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) : F t ≤ 0 := by
  have ha : AntitoneOn F (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    · exact fun r hr => (hd r (interior_subset hr)).differentiableWithinAt
    · exact fun r hr => hder r (interior_subset hr)
  apply ge_of_tendsto hi
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds ht)] with r hr hrt
  exact ha hr ht hrt.le

theorem evolution_nonpositive {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q q' : ℝ → Lp ℝ 2 μ}
    (hd : ∀ t, 0 < t → HasDerivAt q (q' t) t)
    (he : ∀ t, 0 < t → inner ℝ (Lp.posPart (q t)) (q' t) ≤ 0)
    (hi : Tendsto q (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂μ, q t x ≤ 0 := by
  have hp0 : Lp.posPart (0 : Lp ℝ 2 μ) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (0 : Lp ℝ 2 μ), Lp.coeFn_zero ℝ 2 μ] with x hx hz
    simp only [hx, hz, Pi.zero_apply, max_self]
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
