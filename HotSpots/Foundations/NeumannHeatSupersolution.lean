import HotSpots.Foundations.NeumannHeatOrder

/-! A full-test elliptic supersolution gives a linear-in-time bound for
the actual Neumann heat, through its constructed resolvents and Euler limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {K : Set (Space d)} (W : Weight K)
  [IsFiniteMeasure (volume.restrict K)]
  (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

include ho hb hc hn

theorem neumannStep_supersolution (q : graph W) (C : ℝ)
    (hq : ∀ v : graph W, (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x) →
      0 ≤ energy W q v + C * inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W v))
    (s : ℝ) (hs : 0 < s) :
    ∀ᵐ x ∂W.measure, neumannStep W s hs (scalarMap W q) x ≤ scalarMap W q x + s * C := by
  let u := neumannStepLift W s hs (scalarMap W q)
  let z := q + (s * C) • constantOne W - u
  let v := negativePart W ho hb hc hn z
  have hv := negativePart_nonneg W ho hb hc hn z
  have hp := mul_nonneg hs.le (hq v hv)
  have hu := neumannStep_variational W s hs (scalarMap W q) v
  change inner ℝ (scalarMap W u) (scalarMap W v) + s * energy W u v =
    inner ℝ (scalarMap W q) (scalarMap W v) at hu
  have he : inner ℝ (scalarMap W z) (scalarMap W v) + s * energy W z v =
      s * (energy W q v + C * inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W v)) := by
    dsimp only [z]
    simp only [energy, map_sub, map_add, map_smul, constantOne_gradient, constantOne_scalar,
      smul_zero, add_zero, inner_sub_left, inner_add_left, real_inner_smul_left] at hu ⊢
    nlinarith [hu]
  have hi := negativePart_inner W ho hb hc hn z
  have hE := negativePart_energy W ho hb hc hn z
  change inner ℝ (scalarMap W z) (scalarMap W v) = -‖scalarMap W v‖ ^ 2 at hi
  change energy W z v = -energy W v v at hE
  rw [hi, hE] at he
  have hzero : ‖scalarMap W v‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖scalarMap W v‖, mul_nonneg hs.le (energy_nonneg W v)]
  have hz := nonneg_of_negativePart_zero W ho hb hc hn z
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  have hzs : scalarMap W z =
      scalarMap W q + (s * C) • FiniteMean.oneL2 W.measure - neumannStep W s hs (scalarMap W q) := by
    simp only [z, u, map_sub, map_add, map_smul, constantOne_scalar, neumannStepLift_scalar]
  rw [hzs] at hz
  filter_upwards [hz,
    Lp.coeFn_sub (scalarMap W q + (s * C) • FiniteMean.oneL2 W.measure)
      (neumannStep W s hs (scalarMap W q)),
    Lp.coeFn_add (scalarMap W q) ((s * C) • FiniteMean.oneL2 W.measure),
    OrderL2.smul_one_ae W.measure (s * C)] with x hx hsub hadd hconst
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hconst] at hx
  linarith

theorem neumannStep_iterate_supersolution (q : graph W) (C : ℝ)
    (hq : ∀ v : graph W, (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x) →
      0 ≤ energy W q v + C * inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W v))
    (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ∀ᵐ x ∂W.measure, ((neumannStep W s hs)^[n] (scalarMap W q)) x ≤
      scalarMap W q x + (n : ℝ) * s * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstart : ∀ᵐ x ∂W.measure, ((neumannStep W s hs)^[n] (scalarMap W q)) x ≤
        (scalarMap W q + ((n : ℝ) * s * C) • FiniteMean.oneL2 W.measure) x := by
      filter_upwards [ih,
        Lp.coeFn_add (scalarMap W q) (((n : ℝ) * s * C) • FiniteMean.oneL2 W.measure),
        OrderL2.smul_one_ae W.measure ((n : ℝ) * s * C)] with x hx hadd hconst
      simpa only [hadd, Pi.add_apply, hconst] using hx
    have hnext := neumannStep_order W ho hb hc hn s hs _ _ hstart
    rw [map_add, neumannStep_constant W ho hn s hs] at hnext
    rw [Function.iterate_succ_apply']
    filter_upwards [hnext, neumannStep_supersolution W ho hb hc hn q C hq s hs,
      Lp.coeFn_add (neumannStep W s hs (scalarMap W q))
        (((n : ℝ) * s * C) • FiniteMean.oneL2 W.measure),
      OrderL2.smul_one_ae W.measure ((n : ℝ) * s * C)] with x hx hq1 hadd hconst
    rw [hadd, Pi.add_apply, hconst] at hx
    push_cast
    nlinarith

theorem neumannHeat_supersolution (hd : 0 < d) (q : graph W) (C : ℝ)
    (hq : ∀ v : graph W, (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x) →
      0 ≤ energy W q v + C * inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W v))
    (t : ℝ≥0) :
    ∀ᵐ x ∂W.measure, neumannHeat W hd ho hb hc hn t (scalarMap W q) x ≤
      scalarMap W q x + (t : ℝ) * C := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simp only [neumannHeat_zero, ContinuousLinearMap.id_apply, NNReal.coe_zero, zero_mul, add_zero]
    exact Eventually.of_forall fun _ => le_rfl
  · let b := scalarMap W q + ((t : ℝ) * C) • FiniteMean.oneL2 W.measure
    have hnlim := neumannHeat_euler_tendsto W hd ho hb hc hn t ht (scalarMap W q)
    have hlim : Tendsto
        (fun n => b - Variational.eulerApprox (scalarMap W) (scalarMap_norm_le_one W) t ht n
          (scalarMap W q)) atTop (𝓝 (b - neumannHeat W hd ho hb hc hn t (scalarMap W q))) :=
      tendsto_const_nhds.sub hnlim
    have hupper : ∀ᵐ x ∂W.measure, 0 ≤ (b - neumannHeat W hd ho hb hc hn t (scalarMap W q)) x := by
      apply OrderL2.nonneg_of_tendsto hlim
      intro n
      have hn := neumannStep_iterate_supersolution W ho hb hc hn q C hq
        ((t : ℝ) / (n + 1)) (div_pos ht (by positivity)) (n + 1)
      have hcoef : ((n + 1 : ℕ) : ℝ) * ((t : ℝ) / (n + 1)) * C = (t : ℝ) * C := by
        push_cast
        field_simp
      rw [hcoef] at hn
      filter_upwards [hn, Lp.coeFn_sub b
        (Variational.eulerApprox (scalarMap W) (scalarMap_norm_le_one W) t ht n (scalarMap W q)),
        Lp.coeFn_add (scalarMap W q) (((t : ℝ) * C) • FiniteMean.oneL2 W.measure),
        OrderL2.smul_one_ae W.measure ((t : ℝ) * C)] with x hx hsub hadd hconst
      rw [hsub, Pi.sub_apply]
      change 0 ≤ (scalarMap W q + ((t : ℝ) * C) • FiniteMean.oneL2 W.measure) x - _
      rw [hadd, Pi.add_apply, hconst]
      exact sub_nonneg.mpr hx
    filter_upwards [hupper, Lp.coeFn_sub b (neumannHeat W hd ho hb hc hn t (scalarMap W q)),
      Lp.coeFn_add (scalarMap W q) (((t : ℝ) * C) • FiniteMean.oneL2 W.measure),
      OrderL2.smul_one_ae W.measure ((t : ℝ) * C)] with x hx hsub hadd hconst
    rw [hsub, Pi.sub_apply] at hx
    change 0 ≤ (scalarMap W q + ((t : ℝ) * C) • FiniteMean.oneL2 W.measure) x - _ at hx
    rw [hadd, Pi.add_apply, hconst] at hx
    exact sub_nonneg.mp hx

end HotSpots.WeightedSobolev
