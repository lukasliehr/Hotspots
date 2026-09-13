import HotSpots.Foundations.DirichletSubcritical
import HotSpots.Foundations.LpClosedOrder

/-! Monotone Poisson iteration and its exact geometric convergence rate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  [IsFiniteMeasure (volume.restrict D)] (hground : 0 < value W hd ho hb hc hn 0)

def poissonIterate (μ : ℝ) : ℕ → ScalarL2 W
  | 0 => FiniteMean.oneL2 W.measure
  | n + 1 => FiniteMean.oneL2 W.measure + μ • poisson W hd ho hb hc hn hground (poissonIterate μ n)

theorem poissonIterate_ge_one (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ) :
    ∀ᵐ x ∂W.measure, 1 ≤ poissonIterate W hd ho hb hc hn hground μ n x := by
  induction n with
  | zero => exact (FiniteMean.oneL2_ae W.measure).mono fun _ hx => hx.ge
  | succ n ih =>
    have houtpos := poisson_nonnegative W hd ho hb hc hn hground (poissonIterate W hd ho hb hc hn hground μ n)
      (ih.mono fun _ hx => zero_le_one.trans hx)
    change ∀ᵐ x ∂W.measure, 1 ≤ (FiniteMean.oneL2 W.measure +
      μ • poisson W hd ho hb hc hn hground (poissonIterate W hd ho hb hc hn hground μ n)) x
    filter_upwards [houtpos, Lp.coeFn_add (FiniteMean.oneL2 W.measure)
      (μ • poisson W hd ho hb hc hn hground (poissonIterate W hd ho hb hc hn hground μ n)),
      Lp.coeFn_smul μ (poisson W hd ho hb hc hn hground (poissonIterate W hd ho hb hc hn hground μ n)),
      FiniteMean.oneL2_ae W.measure] with x hp ha hs h1
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1]
    exact le_add_of_nonneg_right (mul_nonneg hμ hp)

theorem poissonIterate_le_succ (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ) :
    ∀ᵐ x ∂W.measure, poissonIterate W hd ho hb hc hn hground μ n x ≤
      poissonIterate W hd ho hb hc hn hground μ (n + 1) x := by
  induction n with
  | zero =>
    filter_upwards [poissonIterate_ge_one W hd ho hb hc hn hground μ hμ 1,
      FiniteMean.oneL2_ae W.measure] with x hx h1
    change FiniteMean.oneL2 W.measure x ≤ _
    rwa [h1]
  | succ n ih =>
    have hp := poisson_order W hd ho hb hc hn hground _ _ ih
    let a := poisson W hd ho hb hc hn hground (poissonIterate W hd ho hb hc hn hground μ n)
    let b := poisson W hd ho hb hc hn hground (poissonIterate W hd ho hb hc hn hground μ (n + 1))
    change ∀ᵐ x ∂W.measure, (FiniteMean.oneL2 W.measure + μ • a) x ≤
      (FiniteMean.oneL2 W.measure + μ • b) x
    filter_upwards [hp, Lp.coeFn_add (FiniteMean.oneL2 W.measure) (μ • a),
      Lp.coeFn_add (FiniteMean.oneL2 W.measure) (μ • b), Lp.coeFn_smul μ a, Lp.coeFn_smul μ b]
      with x hx ha hb' hsa hsb
    rw [ha, hb', Pi.add_apply, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hμ)

theorem poissonIterate_error (μ : ℝ) (hμ : 0 ≤ μ) {u : ScalarL2 W}
    (hu : u = FiniteMean.oneL2 W.measure + μ • poisson W hd ho hb hc hn hground u) (n : ℕ) :
    ‖poissonIterate W hd ho hb hc hn hground μ n - u‖ ≤
      (μ / value W hd ho hb hc hn 0) ^ n * ‖FiniteMean.oneL2 W.measure - u‖ := by
  induction n with
  | zero => simp only [poissonIterate, pow_zero, one_mul, le_refl]
  | succ n ih =>
    let f := poissonIterate W hd ho hb hc hn hground μ n
    let K := poisson W hd ho hb hc hn hground
    have he : poissonIterate W hd ho hb hc hn hground μ (n + 1) - u = μ • K (f - u) := by
      change FiniteMean.oneL2 W.measure + μ • K f - u = _
      calc
        _ = (FiniteMean.oneL2 W.measure + μ • K f) - (FiniteMean.oneL2 W.measure + μ • K u) :=
          congrArg (fun v => (FiniteMean.oneL2 W.measure + μ • K f) - v) hu
        _ = _ := by rw [map_sub, smul_sub]; abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
    calc
      _ ≤ μ * (‖f - u‖ / value W hd ho hb hc hn 0) :=
        mul_le_mul_of_nonneg_left (poisson_norm_le W hd ho hb hc hn hground (f - u)) hμ
      _ = (μ / value W hd ho hb hc hn 0) * ‖f - u‖ := by ring
      _ ≤ (μ / value W hd ho hb hc hn 0) *
          ((μ / value W hd ho hb hc hn 0) ^ n * ‖FiniteMean.oneL2 W.measure - u‖) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg hμ hground.le)
      _ = _ := by rw [pow_succ]; ring

theorem poissonIterate_tendsto (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0) :
    Tendsto (poissonIterate W hd ho hb hc hn hground μ) atTop
      (𝓝 (scalarMap W (solution W hd ho hb hc hn μ hμ hgap))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ hground.le)
    ((div_lt_one hground).mpr hgap)).mul_const
      ‖FiniteMean.oneL2 W.measure - scalarMap W (solution W hd ho hb hc hn μ hμ hgap)‖
  simp only [zero_mul] at hp
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    poissonIterate_error W hd ho hb hc hn hground μ hμ
      (solution_poisson_fixed W hd ho hb hc hn μ hμ hgap) n) hp

theorem poissonIterate_parameter_le {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) (n : ℕ) :
    ∀ᵐ x ∂W.measure, poissonIterate W hd ho hb hc hn hground μ n x ≤
      poissonIterate W hd ho hb hc hn hground ν n x := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ n ih =>
    let a := poisson W hd ho hb hc hn hground (poissonIterate W hd ho hb hc hn hground μ n)
    let b := poisson W hd ho hb hc hn hground (poissonIterate W hd ho hb hc hn hground ν n)
    have hp := poisson_order W hd ho hb hc hn hground _ _ ih
    have houtpos := poisson_nonnegative W hd ho hb hc hn hground (poissonIterate W hd ho hb hc hn hground ν n)
      ((poissonIterate_ge_one W hd ho hb hc hn hground ν (hμ.trans hμν) n).mono fun _ hx => zero_le_one.trans hx)
    change ∀ᵐ x ∂W.measure, (FiniteMean.oneL2 W.measure + μ • a) x ≤
      (FiniteMean.oneL2 W.measure + ν • b) x
    filter_upwards [hp, houtpos, Lp.coeFn_add (FiniteMean.oneL2 W.measure) (μ • a),
      Lp.coeFn_add (FiniteMean.oneL2 W.measure) (ν • b), Lp.coeFn_smul μ a, Lp.coeFn_smul ν b]
      with x hx hb0 ha hb' hsa hsb
    rw [ha, hb', Pi.add_apply, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hx hμ).trans
      (mul_le_mul_of_nonneg_right hμν hb0))

include hground

theorem solution_parameter_le {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hν : ν < value W hd ho hb hc hn 0) :
    ∀ᵐ x ∂W.measure, scalarMap W (solution W hd ho hb hc hn μ hμ (hμν.trans_lt hν)) x ≤
      scalarMap W (solution W hd ho hb hc hn ν (hμ.trans hμν) hν) x := by
  have ht := (poissonIterate_tendsto W hd ho hb hc hn hground ν (hμ.trans hμν) hν).sub
    (poissonIterate_tendsto W hd ho hb hc hn hground μ hμ (hμν.trans_lt hν))
  have hp : ∀ᵐ x ∂W.measure,
      0 ≤ (scalarMap W (solution W hd ho hb hc hn ν (hμ.trans hμν) hν) -
        scalarMap W (solution W hd ho hb hc hn μ hμ (hμν.trans_lt hν))) x := by
    apply OrderL2.nonneg_of_tendsto ht
    intro n
    filter_upwards [poissonIterate_parameter_le W hd ho hb hc hn hground hμ hμν n,
      Lp.coeFn_sub (poissonIterate W hd ho hb hc hn hground ν n) (poissonIterate W hd ho hb hc hn hground μ n)]
      with x hx he
    rw [he, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  filter_upwards [hp, Lp.coeFn_sub (scalarMap W (solution W hd ho hb hc hn ν (hμ.trans hμν) hν))
    (scalarMap W (solution W hd ho hb hc hn μ hμ (hμν.trans_lt hν)))] with x hx he
  rw [he, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

end HotSpots.Dirichlet
