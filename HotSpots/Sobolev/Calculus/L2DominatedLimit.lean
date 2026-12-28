import HotSpots.Sobolev.Calculus.SobolevLimit

/-! Dominated a.e. limits retain L2 membership and converge in squared L2
error. The input functions need only be a.e. strongly measurable. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Composition

theorem dominated_limit {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {u : ℕ → α → E} {v : α → E} {B : α → ℝ}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hB : MemLp B 2 μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ ‖B x‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    MemLp v 2 μ ∧ Tendsto (fun n => ∫ x, ‖u n x - v x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hv : AEStronglyMeasurable v μ := aestronglyMeasurable_of_tendsto_ae atTop hu ht
  have hvb : ∀ᵐ x ∂μ, ‖v x‖ ≤ ‖B x‖ := by
    filter_upwards [ht, ae_all_iff.mpr hb] with x hx hbx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbx)
  refine ⟨hB.of_le hv hvb, ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖u n x - v x‖ ^ 2) (f := fun _ => (0 : ℝ))
    (fun x => 4 * ‖B x‖ ^ 2) (fun n => ((hu n).sub hv).norm.pow 2)
    (hB.norm.integrable_sq.const_mul 4) ?_ ?_
  · simpa only [integral_zero] using h
  · intro n
    filter_upwards [hb n, hvb] with x hux hvx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hn : ‖u n x - v x‖ ≤ 2 * ‖B x‖ :=
      (norm_sub_le _ _).trans (by linarith)
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
    nlinarith
  · filter_upwards [ht] with x hx
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hx.sub (tendsto_const_nhds (x := v x))).norm.pow 2

end HotSpots.L2Composition
