import HotSpots.Sobolev.Calculus.AbsoluteValueConvergence

/-! Continuous positive and negative parts on the actual unweighted graph,
with their scalar and gradient representatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)}
variable (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

def positivePart (u : graph K) : graph K := (1 / 2 : ℝ) • (absolute ho hb hc hn u + u)

def negativePart (u : graph K) : graph K := positivePart ho hb hc hn (-u)

theorem positivePart_continuous : Continuous (positivePart ho hb hc hn) := by
  unfold positivePart
  exact (continuous_const (y := (1 / 2 : ℝ))).smul ((absolute_continuous ho hb hc hn).add continuous_id)

theorem negativePart_continuous : Continuous (negativePart ho hb hc hn) :=
  (positivePart_continuous ho hb hc hn).comp continuous_neg

theorem positivePart_scalar (u : graph K) :
    scalarMap K (positivePart ho hb hc hn u) =ᵐ[volume.restrict K]
      fun x => max (scalarMap K u x) 0 := by
  unfold positivePart
  rw [map_smul, map_add]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (scalarMap K (absolute ho hb hc hn u) + scalarMap K u),
    Lp.coeFn_add (scalarMap K (absolute ho hb hc hn u)) (scalarMap K u), absolute_scalar ho hb hc hn u]
    with x hsm hadd habs
  rw [hsm]
  change (1 / 2 : ℝ) * (scalarMap K (absolute ho hb hc hn u) + scalarMap K u) x = _
  rw [hadd, Pi.add_apply, habs]
  exact AbsoluteValue.half_abs_add _

theorem positivePart_gradient (u : graph K) :
    gradientMap K (positivePart ho hb hc hn u) =ᵐ[volume.restrict K]
      fun x => if 0 < scalarMap K u x then gradientMap K u x else 0 := by
  unfold positivePart
  rw [map_smul, map_add]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (gradientMap K (absolute ho hb hc hn u) + gradientMap K u),
    Lp.coeFn_add (gradientMap K (absolute ho hb hc hn u)) (gradientMap K u),
    absolute_gradient ho hb hc hn u, (hasH1Gradient u).zero_on_level ho hb hc hn 0]
    with x hsm hadd habs hz
  rw [hsm]
  change (1 / 2 : ℝ) • (gradientMap K (absolute ho hb hc hn u) + gradientMap K u) x = _
  rw [hadd, Pi.add_apply, habs]
  exact AbsoluteValue.half_signum_add _ _ hz

theorem negativePart_scalar (u : graph K) :
    scalarMap K (negativePart ho hb hc hn u) =ᵐ[volume.restrict K]
      fun x => max (-scalarMap K u x) 0 := by
  have h := positivePart_scalar ho hb hc hn (-u)
  rw [map_neg] at h
  filter_upwards [h, Lp.coeFn_neg (scalarMap K u)] with x hx hneg
  simpa only [negativePart, hneg, Pi.neg_apply] using hx

theorem negativePart_gradient (u : graph K) :
    gradientMap K (negativePart ho hb hc hn u) =ᵐ[volume.restrict K]
      fun x => if scalarMap K u x < 0 then -gradientMap K u x else 0 := by
  have h := positivePart_gradient ho hb hc hn (-u)
  rw [map_neg, map_neg] at h
  filter_upwards [h, Lp.coeFn_neg (scalarMap K u), Lp.coeFn_neg (gradientMap K u)] with x hx hs hg
  simpa only [negativePart, hs, hg, Pi.neg_apply, neg_pos] using hx

theorem positivePart_tendsto {ι : Type*} {l : Filter ι} {u : ι → graph K} {v : graph K}
    (ht : Tendsto u l (𝓝 v)) : Tendsto (fun i => positivePart ho hb hc hn (u i)) l (𝓝 (positivePart ho hb hc hn v)) :=
  ((positivePart_continuous ho hb hc hn).tendsto v).comp ht

theorem negativePart_tendsto {ι : Type*} {l : Filter ι} {u : ι → graph K} {v : graph K}
    (ht : Tendsto u l (𝓝 v)) : Tendsto (fun i => negativePart ho hb hc hn (u i)) l (𝓝 (negativePart ho hb hc hn v)) :=
  ((negativePart_continuous ho hb hc hn).tendsto v).comp ht

end HotSpots.Sobolev
