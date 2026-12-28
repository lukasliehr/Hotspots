import HotSpots.Sobolev.Calculus.BoundedL2Composition
import HotSpots.Sobolev.Calculus.L2DominatedLimit

/-! L2 convergence for bounded multipliers when their products with the
limiting vector converge a.e.; the multipliers themselves may be discontinuous. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Composition

theorem bounded_multiplier_product_tendsto {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℕ → α → ℝ} {d : α → ℝ} {G : ℕ → α → E} {H : α → E}
    (hD : ∀ n, AEStronglyMeasurable (D n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖D n x‖ ≤ 1)
    (hG : ∀ n, MemLp (G n) 2 μ) (hH : MemLp H 2 μ)
    (hp : ∀ᵐ x ∂μ, Tendsto (fun n => D n x • H x) atTop (𝓝 (d x • H x)))
    (hv : Tendsto (fun n => ∫ x, ‖G n x - H x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖D n x • G n x - d x • H x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hfixed n := bounded_smul_memLp (hD n) hH (hb n)
  have hprod n := bounded_smul_memLp (hD n) (hG n) (hb n)
  have hdom := dominated_limit (μ := μ) (u := fun n x => D n x • H x)
    (v := fun x => d x • H x) (B := fun x => ‖H x‖)
    (fun n => (hfixed n).1) hH.norm ?_ hp
  · apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (g := fun n => 2 * (∫ x, ‖G n x - H x‖ ^ 2 ∂μ) +
        2 * (∫ x, ‖D n x • H x - d x • H x‖ ^ 2 ∂μ))
    · intro n
      have hi1 : Integrable (fun x => 2 * ‖G n x - H x‖ ^ 2) μ := by
        simpa only [Pi.sub_apply] using ((hG n).sub hH).norm.integrable_sq.const_mul 2
      have hi2 : Integrable (fun x => 2 * ‖D n x • H x - d x • H x‖ ^ 2) μ := by
        simpa only [Pi.sub_apply] using ((hfixed n).sub hdom.1).norm.integrable_sq.const_mul 2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
      apply integral_mono_ae ((hprod n).sub hdom.1).norm.integrable_sq (hi1.add hi2)
      filter_upwards [hb n] with x hx
      change ‖D n x • G n x - d x • H x‖ ^ 2 ≤
        2 * ‖G n x - H x‖ ^ 2 + 2 * ‖D n x • H x - d x • H x‖ ^ 2
      have he : D n x • G n x - d x • H x =
          D n x • (G n x - H x) + (D n x • H x - d x • H x) := by
        rw [smul_sub]
        abel
      have hn : ‖D n x • G n x - d x • H x‖ ≤
          ‖G n x - H x‖ + ‖D n x • H x - d x • H x‖ := by
        rw [he]
        apply (norm_add_le _ _).trans
        rw [norm_smul]
        apply add_le_add _ le_rfl
        exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _)
      have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
      nlinarith [sq_nonneg (‖G n x - H x‖ - ‖D n x • H x - d x • H x‖)]
    · simpa only [mul_zero, zero_add] using (hv.const_mul 2).add (hdom.2.const_mul 2)
  · intro n
    filter_upwards [hb n] with x hx
    rw [norm_smul, norm_norm]
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _)

end HotSpots.L2Composition
