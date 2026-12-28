import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-! Explicit density lower bounds control the inverse weighted Sobolev
map with constants independent of the bounds stored in its construction. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_fromBase_lower_of_bound (w : BoundedWeight μ) (c : ℝ)
    (hc : ∀ᵐ x ∂μ, c ≤ (w.density x : ℝ)) (f : Lp F 2 μ) :
    c * ‖f‖ ^ 2 ≤ ‖w.fromBase F f‖ ^ 2 := by
  rw [w.norm_fromBase_sq, l2_norm_sq_integral, ← integral_const_mul]
  apply integral_mono_ae ((Lp.memLp f).norm.integrable_sq.const_mul c)
    (w.density_norm_sq_integrable f)
  filter_upwards [hc] with x hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

end HotSpots.BoundedWeight

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

theorem norm_graphEquiv_lower_of_bound (w : Weight K) (c : ℝ)
    (hc : ∀ᵐ x ∂volume.restrict K, c ≤ (w.density x : ℝ)) (u : Sobolev.graph K) :
    c * ‖u‖ ^ 2 ≤ ‖graphEquiv w u‖ ^ 2 := by
  change c * ‖u.val‖ ^ 2 ≤ ‖ambientEquiv w u.val‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [ambientEquiv_fst, ambientEquiv_snd]
  rw [mul_add]
  exact add_le_add (w.norm_fromBase_lower_of_bound c hc u.val.fst)
    (w.norm_fromBase_lower_of_bound c hc u.val.snd)

theorem norm_toBaseGraph_le_of_bound (w : Weight K) {c : ℝ} (hc : 0 < c)
    (hd : ∀ᵐ x ∂volume.restrict K, c ≤ (w.density x : ℝ)) (u : graph w) :
    ‖toBaseGraph w u‖ ≤ (Real.sqrt c)⁻¹ * ‖u‖ := by
  have hb := norm_graphEquiv_lower_of_bound w c hd ((graphEquiv w).symm u)
  rw [(graphEquiv w).apply_symm_apply] at hb
  have hs : Real.sqrt c * ‖toBaseGraph w u‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact hb
  have hp : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h : ‖toBaseGraph w u‖ ≤ ‖u‖ / Real.sqrt c :=
    (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hs)
  simpa only [div_eq_mul_inv, mul_comm] using h

end HotSpots.WeightedSobolev
