import HotSpots.Foundations.DirichletHeatIntegral
import HotSpots.Foundations.DirichletHeatBlocks
import HotSpots.Foundations.LpIntegralOrder
import HotSpots.Foundations.ExponentialBlockSum

/-! A one-time Dirichlet heat bound gives an essential bound for the actual
subcritical boundary-one solution through finite time integrals. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Finset
open scoped Topology NNReal
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  [IsFiniteMeasure (volume.restrict D)]

theorem heat_one_after_block_bound (T : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hheat : ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn T (FiniteMean.oneL2 W.measure) x ≤ δ)
    (n : ℕ) {t : ℝ} (ht : (n : ℝ) * T ≤ t) :
    ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn t.toNNReal (FiniteMean.oneL2 W.measure) x ≤ δ ^ n := by
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) T.coe_nonneg).trans ht
  have hs0 : 0 ≤ t - (n : ℝ) * T := sub_nonneg.mpr ht
  have he : t.toNNReal = n * T + (t - (n : ℝ) * T).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal t ht0,
      Real.coe_toNNReal _ hs0]
    ring
  rw [he]
  exact (heat_one_block_remainder_bound W hd ho hb hc hn T _ δ hδ hheat n).mono fun _ hx => hx.2

theorem finite_heat_majorant (μ : ℝ) (hμ : 0 ≤ μ) (T : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hheat : ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn T (FiniteMean.oneL2 W.measure) x ≤ δ)
    (hsmall : δ * Real.exp (μ * T) < 1) (N : ℕ) :
    ∀ᵐ x ∂W.measure,
      (μ • heatIntegral W hd ho hb hc hn μ (FiniteMean.oneL2 W.measure) ((N : ℝ) * T)) x ≤
        (Real.exp (μ * T) - 1) / (1 - δ * Real.exp (μ * T)) := by
  let F : ℝ → ScalarL2 W := fun t => (μ * Real.exp (μ * t)) •
    heat W hd ho hb hc hn t.toNNReal (FiniteMean.oneL2 W.measure)
  let B : ℕ → ℝ := fun n => ∫ t in (n : ℝ) * T..((n + 1 : ℕ) : ℝ) * T,
    δ ^ n * (μ * Real.exp (μ * t))
  let C := (Real.exp (μ * T) - 1) / (1 - δ * Real.exp (μ * T))
  have hF : Continuous F :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
      ((heat_continuous W hd ho hb hc hn (FiniteMean.oneL2 W.measure)).comp continuous_real_toNNReal)
  have hblock (n : ℕ) : ∀ᵐ x ∂W.measure,
      (∫ t in (n : ℝ) * T..((n + 1 : ℕ) : ℝ) * T, F t) x ≤ B n := by
    apply OrderL2.intervalIntegral_upper_bound (g := fun t : ℝ => δ ^ n * (μ * Real.exp (μ * t)))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) T.coe_nonneg)
      (hF.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)
    intro t ht
    filter_upwards [heat_one_after_block_bound W hd ho hb hc hn T δ hδ hheat n ht.1,
      Lp.coeFn_smul (μ * Real.exp (μ * t))
        (heat W hd ho hb hc hn t.toNNReal (FiniteMean.oneL2 W.measure))] with x hx he
    change ((μ * Real.exp (μ * t)) • heat W hd ho hb hc hn t.toNNReal (FiniteMean.oneL2 W.measure)) x ≤ _
    rw [he, Pi.smul_apply, smul_eq_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hx (mul_nonneg hμ (Real.exp_pos (μ * t)).le)
  have hsum : (∑ n ∈ range N, ∫ t in (n : ℝ) * T..((n + 1 : ℕ) : ℝ) * T, F t) =
      μ • heatIntegral W hd ho hb hc hn μ (FiniteMean.oneL2 W.measure) ((N : ℝ) * T) := by
    calc
      _ = ∫ t in (0 : ℝ)..((N : ℝ) * T), F t := by
        simpa only [Nat.cast_zero, zero_mul] using
          (intervalIntegral.sum_integral_adjacent_intervals
            (a := fun n : ℕ => (n : ℝ) * T) (n := N) (fun _ _ => hF.intervalIntegrable _ _))
      _ = _ := by
        simp only [F, mul_smul, intervalIntegral.integral_smul, heatIntegral]
  have hblocks (n : ℕ) : (∫ t in (n : ℝ) * T..((n + 1 : ℕ) : ℝ) * T, F t) ≤
      B n • FiniteMean.oneL2 W.measure := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [hblock n, FiniteMean.smul_oneL2_ae W.measure (B n)] with x hx he
    rwa [he]
  have hsumB : (∑ n ∈ range N, B n • FiniteMean.oneL2 W.measure) ≤ C • FiniteMean.oneL2 W.measure := by
    rw [← Finset.sum_smul]
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [FiniteMean.smul_oneL2_ae W.measure (∑ n ∈ range N, B n),
      FiniteMean.smul_oneL2_ae W.measure C] with x hx he
    rw [hx, he]
    exact exponential_block_sum_le hμ T.coe_nonneg hδ hsmall N
  have hle := (Finset.sum_le_sum (fun n (_ : n ∈ range N) => hblocks n)).trans hsumB
  rw [hsum] at hle
  filter_upwards [(Lp.coeFn_le _ _).mpr hle, FiniteMean.smul_oneL2_ae W.measure C] with x hx he
  rwa [he] at hx

theorem solution_bound_from_heat (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : μ < value W hd ho hb hc hn 0) (T : ℝ≥0) (hT : 0 < T) (δ : ℝ) (hδ : 0 ≤ δ)
    (hheat : ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn T (FiniteMean.oneL2 W.measure) x ≤ δ)
    (hsmall : δ * Real.exp (μ * T) < 1) :
    ∀ᵐ x ∂W.measure, scalarMap W (solution W hd ho hb hc hn μ hμ hgap) x ≤
      Real.exp (μ * T) * (1 - δ) / (1 - δ * Real.exp (μ * T)) := by
  have htime : Tendsto (fun N : ℕ => (N : ℝ) * T) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_const (show (0 : ℝ) < T from hT)
  have hz := OrderL2.upper_bound_of_tendsto
    ((solution_heatIntegral_tendsto W hd ho hb hc hn μ hμ hgap).comp htime)
    ((Real.exp (μ * T) - 1) / (1 - δ * Real.exp (μ * T)))
    (finite_heat_majorant W hd ho hb hc hn μ hμ T δ hδ hheat hsmall)
  rw [solution_scalar]
  filter_upwards [hz, Lp.coeFn_add (FiniteMean.oneL2 W.measure)
    (scalarMap W (solutionZ W hd ho hb hc hn μ hμ hgap).val), FiniteMean.oneL2_ae W.measure] with x hx he h1
  rw [he, Pi.add_apply, h1, ← subcritical_heat_bound_algebra hsmall]
  exact add_le_add le_rfl hx

theorem solution_bound_from_heat_weaken (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : μ < value W hd ho hb hc hn 0) (T : ℝ≥0) (hT : 0 < T) (δ E : ℝ) (hδ : 0 ≤ δ)
    (hheat : ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn T (FiniteMean.oneL2 W.measure) x ≤ δ)
    (hE : Real.exp (μ * T) ≤ E) (hsmall : δ * E < 1) :
    ∀ᵐ x ∂W.measure, scalarMap W (solution W hd ho hb hc hn μ hμ hgap) x ≤ E / (1 - δ * E) := by
  have he : δ * Real.exp (μ * T) < 1 := (mul_le_mul_of_nonneg_left hE hδ).trans_lt hsmall
  exact (solution_bound_from_heat W hd ho hb hc hn μ hμ hgap T hT δ hδ hheat he).mono fun _ hx =>
    hx.trans (subcritical_heat_bound_weaken (Real.exp_pos _).le hδ hE hsmall)

end HotSpots.Dirichlet
