import HotSpots.Heat.Semigroup.DirichletHeatSpectrum

/-! Iterating a one-time bound uses only the actual semigroup and its order. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  [IsFiniteMeasure (volume.restrict D)]

theorem heat_one_block_bound (T : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn T (FiniteMean.oneL2 W.measure) x ≤ δ)
    (n : ℕ) : ∀ᵐ x ∂W.measure,
      heat W hd ho hb hc hn (n * T) (FiniteMean.oneL2 W.measure) x ≤ δ ^ n := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, heat_zero, ContinuousLinearMap.id_apply, pow_zero] using
      (FiniteMean.oneL2_ae W.measure).mono (fun _ hx => hx.le)
  | succ n ih =>
    have horder : ∀ᵐ x ∂W.measure,
        heat W hd ho hb hc hn (n * T) (FiniteMean.oneL2 W.measure) x ≤
          (δ ^ n • FiniteMean.oneL2 W.measure) x := by
      filter_upwards [ih, FiniteMean.smul_oneL2_ae W.measure (δ ^ n)] with x hx he
      rwa [he]
    have hout := heat_order W hd ho hb hc hn T _ _ horder
    have htime : (↑(n + 1) : ℝ≥0) * T = T + n * T := by push_cast; ring
    rw [htime, heat_add, ContinuousLinearMap.comp_apply]
    rw [map_smul] at hout
    filter_upwards [hout, Lp.coeFn_smul (δ ^ n) (heat W hd ho hb hc hn T (FiniteMean.oneL2 W.measure)), hT]
      with x hx he ht
    rw [he, Pi.smul_apply, smul_eq_mul] at hx
    exact hx.trans (by simpa only [pow_succ] using mul_le_mul_of_nonneg_left ht (pow_nonneg hδ n))

theorem heat_one_block_remainder_bound (T s : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : ∀ᵐ x ∂W.measure, heat W hd ho hb hc hn T (FiniteMean.oneL2 W.measure) x ≤ δ)
    (n : ℕ) : ∀ᵐ x ∂W.measure,
      0 ≤ heat W hd ho hb hc hn (n * T + s) (FiniteMean.oneL2 W.measure) x ∧
      heat W hd ho hb hc hn (n * T + s) (FiniteMean.oneL2 W.measure) x ≤ δ ^ n := by
  have horder : ∀ᵐ x ∂W.measure,
      heat W hd ho hb hc hn (n * T) (FiniteMean.oneL2 W.measure) x ≤
        (δ ^ n • FiniteMean.oneL2 W.measure) x := by
    filter_upwards [heat_one_block_bound W hd ho hb hc hn T δ hδ hT n,
      FiniteMean.smul_oneL2_ae W.measure (δ ^ n)] with x hx he
    rwa [he]
  have hout := heat_order W hd ho hb hc hn s _ _ horder
  rw [map_smul] at hout
  have hnneg := heat_one_bounds W hd ho hb hc hn (n * T + s)
  rw [add_comm (n * T) s, heat_add, ContinuousLinearMap.comp_apply] at hnneg ⊢
  filter_upwards [hnneg, hout,
    Lp.coeFn_smul (δ ^ n) (heat W hd ho hb hc hn s (FiniteMean.oneL2 W.measure)),
    heat_one_bounds W hd ho hb hc hn s] with x hp hx he hs
  rw [he, Pi.smul_apply, smul_eq_mul] at hx
  exact ⟨hp.1, hx.trans (mul_le_of_le_one_right (pow_nonneg hδ n) hs.2)⟩

end HotSpots.Dirichlet
