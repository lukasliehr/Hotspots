import HotSpots.Sobolev.Calculus.SobolevTruncation
import HotSpots.Core.Interval.WeightedGraphChange

/-! Continuous truncations on the actual weighted graph, transported through
the canonical graph equivalence with verified scalar and gradient formulas. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

theorem scalar_toBaseGraph_ae (u : graph W) :
    Sobolev.scalarMap K (toBaseGraph W u) =ᵐ[W.measure] scalarMap W u :=
  W.ae_iff.mpr (W.toBase_ae ℝ (scalarMap W u))

theorem gradient_toBaseGraph_ae (u : graph W) :
    Sobolev.gradientMap K (toBaseGraph W u) =ᵐ[W.measure] gradientMap W u :=
  W.ae_iff.mpr (W.toBase_ae (Space d) (gradientMap W u))

def absolute (u : graph W) : graph W :=
  graphEquiv W (Sobolev.absolute ho hb hc hn (toBaseGraph W u))

theorem absolute_continuous : Continuous (absolute W ho hb hc hn) :=
  (graphEquiv W).continuous.comp ((Sobolev.absolute_continuous ho hb hc hn).comp (toBaseGraph W).continuous)

theorem absolute_scalar (u : graph W) :
    scalarMap W (absolute W ho hb hc hn u) =ᵐ[W.measure] fun x => |scalarMap W u x| := by
  unfold absolute
  rw [scalar_graphEquiv]
  filter_upwards [W.fromBase_ae ℝ (Sobolev.scalarMap K (Sobolev.absolute ho hb hc hn (toBaseGraph W u))),
    W.ae_iff.mpr (Sobolev.absolute_scalar ho hb hc hn (toBaseGraph W u)), scalar_toBaseGraph_ae W u]
    with x hx habs hu
  rw [hx, habs, hu]

theorem absolute_gradient (u : graph W) :
    gradientMap W (absolute W ho hb hc hn u) =ᵐ[W.measure]
      fun x => AbsoluteValue.signum (scalarMap W u x) • gradientMap W u x := by
  unfold absolute
  rw [gradient_graphEquiv]
  filter_upwards [W.fromBase_ae (Space d)
    (Sobolev.gradientMap K (Sobolev.absolute ho hb hc hn (toBaseGraph W u))),
    W.ae_iff.mpr (Sobolev.absolute_gradient ho hb hc hn (toBaseGraph W u)),
    scalar_toBaseGraph_ae W u, gradient_toBaseGraph_ae W u] with x hx habs hu hg
  rw [hx, habs, hu, hg]

def positivePart (u : graph W) : graph W := (1 / 2 : ℝ) • (absolute W ho hb hc hn u + u)

def negativePart (u : graph W) : graph W := positivePart W ho hb hc hn (-u)

theorem positivePart_continuous : Continuous (positivePart W ho hb hc hn) := by
  unfold positivePart
  exact (continuous_const (y := (1 / 2 : ℝ))).smul ((absolute_continuous W ho hb hc hn).add continuous_id)

theorem negativePart_continuous : Continuous (negativePart W ho hb hc hn) :=
  (positivePart_continuous W ho hb hc hn).comp continuous_neg

theorem positivePart_scalar (u : graph W) :
    scalarMap W (positivePart W ho hb hc hn u) =ᵐ[W.measure]
      fun x => max (scalarMap W u x) 0 := by
  unfold positivePart
  rw [map_smul, map_add]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (scalarMap W (absolute W ho hb hc hn u) + scalarMap W u),
    Lp.coeFn_add (scalarMap W (absolute W ho hb hc hn u)) (scalarMap W u), absolute_scalar W ho hb hc hn u]
    with x hsm hadd habs
  rw [hsm]
  change (1 / 2 : ℝ) * (scalarMap W (absolute W ho hb hc hn u) + scalarMap W u) x = _
  rw [hadd, Pi.add_apply, habs]
  exact AbsoluteValue.half_abs_add _

theorem positivePart_gradient (u : graph W) :
    gradientMap W (positivePart W ho hb hc hn u) =ᵐ[W.measure]
      fun x => if 0 < scalarMap W u x then gradientMap W u x else 0 := by
  unfold positivePart
  rw [map_smul, map_add]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (gradientMap W (absolute W ho hb hc hn u) + gradientMap W u),
    Lp.coeFn_add (gradientMap W (absolute W ho hb hc hn u)) (gradientMap W u),
    absolute_gradient W ho hb hc hn u,
    W.ae_iff.mpr ((hasH1Gradient W u).zero_on_level ho hb hc hn 0)] with x hsm hadd habs hz
  rw [hsm]
  change (1 / 2 : ℝ) • (gradientMap W (absolute W ho hb hc hn u) + gradientMap W u) x = _
  rw [hadd, Pi.add_apply, habs]
  exact AbsoluteValue.half_signum_add _ _ hz

theorem negativePart_scalar (u : graph W) :
    scalarMap W (negativePart W ho hb hc hn u) =ᵐ[W.measure]
      fun x => max (-scalarMap W u x) 0 := by
  have h := positivePart_scalar W ho hb hc hn (-u)
  rw [map_neg] at h
  filter_upwards [h, Lp.coeFn_neg (scalarMap W u)] with x hx hneg
  simpa only [negativePart, hneg, Pi.neg_apply] using hx

theorem negativePart_gradient (u : graph W) :
    gradientMap W (negativePart W ho hb hc hn u) =ᵐ[W.measure]
      fun x => if scalarMap W u x < 0 then -gradientMap W u x else 0 := by
  have h := positivePart_gradient W ho hb hc hn (-u)
  rw [map_neg, map_neg] at h
  filter_upwards [h, Lp.coeFn_neg (scalarMap W u), Lp.coeFn_neg (gradientMap W u)] with x hx hs hg
  simpa only [negativePart, hs, hg, Pi.neg_apply, neg_pos] using hx

theorem positivePart_tendsto {ι : Type*} {l : Filter ι} {u : ι → graph W} {v : graph W}
    (ht : Tendsto u l (𝓝 v)) : Tendsto (fun i => positivePart W ho hb hc hn (u i)) l (𝓝 (positivePart W ho hb hc hn v)) :=
  ((positivePart_continuous W ho hb hc hn).tendsto v).comp ht

theorem negativePart_tendsto {ι : Type*} {l : Filter ι} {u : ι → graph W} {v : graph W}
    (ht : Tendsto u l (𝓝 v)) : Tendsto (fun i => negativePart W ho hb hc hn (u i)) l (𝓝 (negativePart W ho hb hc hn v)) :=
  ((negativePart_continuous W ho hb hc hn).tendsto v).comp ht

end HotSpots.WeightedSobolev
