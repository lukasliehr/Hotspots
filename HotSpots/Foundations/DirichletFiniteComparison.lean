import HotSpots.Foundations.FiniteTimeComparison
import HotSpots.Foundations.DirichletHeatDerivative
import HotSpots.Foundations.ContinuousZeroDirichlet

/-! A weak subsolution with nonpositive boundary data lies below the actual
Dirichlet heat, with initial order interpreted in the domain L2 space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem subsolution_le_heat (g : ℝ → graph W) (g' : ℝ → ScalarL2 W)
    (g₀ f : ScalarL2 W) {T : ℝ} (hT : 0 < T)
    (hg : ∀ t, t ∈ Ioc 0 T → HasDerivAt (fun r => scalarMap W (g r)) (g' t) t)
    (hboundary : ∀ t, t ∈ Ioc 0 T → positivePart W ho hb hc hn (g t) ∈ space W)
    (hweak : ∀ t, t ∈ Ioc 0 T → ∀ v : space W,
      (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x) →
      inner ℝ (g' t) (scalarMap W v.val) + energy W (g t) v.val ≤ 0)
    (hi : Tendsto (fun t => scalarMap W (g t)) (𝓝[>] 0) (𝓝 g₀))
    (h₀ : ∀ᵐ x ∂W.measure, g₀ x ≤ f x) (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, scalarMap W (g T) x ≤ heat W hd ho hb hc hn T.toNNReal f x := by
  let a := heatCurve W hd ho hb hc hn f
  let a' := heatCurveDerivative W hd ho hb hc hn f
  let q : ℝ → ScalarL2 W := fun t => scalarMap W (g t) - a t
  let q' : ℝ → ScalarL2 W := fun t => g' t - a' t
  have hq (t : ℝ) (ht : t ∈ Ioc 0 T) : HasDerivAt q (q' t) t :=
    (hg t ht).sub (heatCurve_hasDerivAt W hd ho hb hc hn f ht.1)
  have he (t : ℝ) (ht : t ∈ Ioc 0 T) : inner ℝ (Lp.posPart (q t)) (q' t) ≤ 0 := by
    let u := heatCurveLift W hd ho hb hc hn f t
    let w : graph W := g t - u.val
    let p := positivePart W ho hb hc hn w
    have hs : scalarMap W w = q t := by
      rw [map_sub, heatCurveLift_scalar W hd ho hb hc hn f ht.1]
    have hpS : scalarMap W p = Lp.posPart (q t) := by
      apply Lp.ext
      filter_upwards [positivePart_scalar W ho hb hc hn w, Lp.coeFn_posPart (q t)] with x hx hy
      rw [hx, hs, hy]
    have hp : p ∈ space W := by
      apply positive_sub_mem_space W ho hb hc hn (hboundary t ht)
      rw [heatCurveLift_scalar W hd ho hb hc hn f ht.1]
      exact heat_nonnegative W hd ho hb hc hn t.toNNReal f hf
    have hpos : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W p x := by
      filter_upwards [positivePart_scalar W ho hb hc hn w] with x hx
      rw [hx]
      exact le_max_right _ _
    have hw := hweak t ht ⟨p, hp⟩ hpos
    change inner ℝ (g' t) (scalarMap W p) + energy W (g t) p ≤ 0 at hw
    have ha : inner ℝ (a' t) (scalarMap W p) = -energy W u.val p :=
      heatCurveDerivative_weak W hd ho hb hc hn f ht.1 ⟨p, hp⟩
    have hew : energy W w p = energy W (g t) p - energy W u.val p := by
      change inner ℝ (gradientMap W (g t - u.val)) (gradientMap W p) = _
      rw [map_sub, inner_sub_left]
      rfl
    have hpp : energy W w p = energy W p p := positivePart_energy_pairing W ho hb hc hn w
    rw [← hpS, real_inner_comm]
    change inner ℝ (g' t - a' t) (scalarMap W p) ≤ 0
    rw [inner_sub_left, ha]
    linarith [energy_nonneg W p]
  have hinit : Tendsto q (𝓝[>] 0) (𝓝 (g₀ - f)) :=
    hi.sub (heatCurve_tendsto_initial W hd ho hb hc hn f)
  have hinit0 : ∀ᵐ x ∂W.measure, (g₀ - f) x ≤ 0 := by
    filter_upwards [h₀, Lp.coeFn_sub g₀ f] with x hx hs
    rw [hs, Pi.sub_apply]
    exact sub_nonpos.mpr hx
  have hle := OrderL2.evolution_nonpositive_on hq he hinit hinit0 (show T ∈ Ioc 0 T from ⟨hT, le_rfl⟩)
  filter_upwards [hle, Lp.coeFn_sub (scalarMap W (g T)) (a T)] with x hx hs
  change (scalarMap W (g T) - a T) x ≤ 0 at hx
  rw [hs, Pi.sub_apply] at hx
  exact sub_nonpos.mp hx

theorem positivePart_mem_of_continuous_boundary {g : graph W} {F : Space d → ℝ}
    (hF : ContinuousOn F (closure D)) (hg : scalarMap W g =ᵐ[W.measure] F)
    (hboundary : ∀ x ∈ frontier D, F x ≤ 0) : positivePart W ho hb hc hn g ∈ space W := by
  have hcont : ContinuousOn (fun x => max (F x) 0) (closure D) :=
    continuous_max.comp_continuousOn (hF.prodMk continuousOn_const)
  apply continuous_zero_boundary_mem_of_bounded W ho hb hc hn hcont
  · filter_upwards [positivePart_scalar W ho hb hc hn g, hg] with x hx he
    rw [hx, he]
  · intro x hx
    exact max_eq_right (hboundary x hx)

end HotSpots.Dirichlet
