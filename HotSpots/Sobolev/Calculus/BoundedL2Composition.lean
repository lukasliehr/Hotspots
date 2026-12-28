import HotSpots.Sobolev.Calculus.SobolevLimit

/-! L2 composition and product limits for bounded continuous coefficients.
These estimates pass the classical chain rule through smooth approximation. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.L2Composition

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lipschitz_memLp [IsFiniteMeasure μ] {F : ℝ → ℝ} {C : ℝ≥0}
    (hF : LipschitzWith C F) {f : α → ℝ} (hf : MemLp f 2 μ) : MemLp (F ∘ f) 2 μ := by
  have hshift : LipschitzWith C (fun t => F t - F 0) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [dist_sub_right] using hF.dist_le_mul x y
  have h := hshift.comp_memLp (sub_self _) hf
  have hsum := h.add (memLp_const (F 0))
  change MemLp (fun x => (F (f x) - F 0) + F 0) 2 μ at hsum
  simpa only [Function.comp_def, sub_add_cancel] using hsum

theorem bounded_smul_memLp {D : α → ℝ} {G : α → E} {C : ℝ}
    (hD : AEStronglyMeasurable D μ) (hG : MemLp G 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖D x‖ ≤ C) : MemLp (fun x => D x • G x) 2 μ := by
  apply hG.of_le_mul (c := C) (hD.smul hG.1)
  filter_upwards [hb] with x hx
  change ‖D x • G x‖ ≤ C * ‖G x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem lipschitz_error_tendsto [IsFiniteMeasure μ] {F : ℝ → ℝ} {C : ℝ≥0}
    (hF : LipschitzWith C F) {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖F (f n x) - F (g x)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (g := fun n => (C : ℝ) ^ 2 * ∫ x, ‖f n x - g x‖ ^ 2 ∂μ)
  · intro n
    rw [← integral_const_mul]
    apply integral_mono ((lipschitz_memLp hF (hf n)).sub (lipschitz_memLp hF hg)).norm.integrable_sq
      (((hf n).sub hg).norm.integrable_sq.const_mul _)
    intro x
    change ‖F (f n x) - F (g x)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ‖f n x - g x‖ ^ 2
    have h := hF.norm_sub_le (f n x) (g x)
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.coe_nonneg (norm_nonneg _))).mpr h
    simpa only [mul_pow] using hs
  · simpa only [mul_zero] using ht.const_mul ((C : ℝ) ^ 2)

theorem coefficient_error_tendsto {D : ℝ → ℝ} {C : ℝ} (hD : Continuous D)
    (hC : 0 ≤ C) (hb : ∀ t, ‖D t‖ ≤ C) {f : ℕ → α → ℝ} {g : α → ℝ} {G : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ) (hG : MemLp G 2 μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, ‖(D (f n x) - D (g x)) • G x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖(D (f n x) - D (g x)) • G x‖ ^ 2) (f := fun _ => (0 : ℝ))
    (fun x => (2 * C) ^ 2 * ‖G x‖ ^ 2)
    (fun n => (((hD.comp_aestronglyMeasurable (hf n)).sub
      (hD.comp_aestronglyMeasurable hg)).smul hG.1).norm.pow 2)
    (hG.norm.integrable_sq.const_mul _) ?_ ?_
  · simpa only [integral_zero] using h
  · intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul]
    have hd : ‖D (f n x) - D (g x)‖ ≤ 2 * C :=
      (norm_sub_le _ _).trans (by linarith [hb (f n x), hb (g x)])
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * C)).mpr hd
    simpa only [mul_pow] using mul_le_mul_of_nonneg_right hs (sq_nonneg ‖G x‖)
  · filter_upwards [ht] with x hx
    have hc := (((hD.tendsto (g x)).comp hx).sub
      (tendsto_const_nhds (x := D (g x)))).smul_const (G x)
    simpa only [Function.comp_def, sub_self, zero_smul, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.norm.pow 2

theorem bounded_coefficient_product_tendsto {D : ℝ → ℝ} {C : ℝ} (hD : Continuous D)
    (hC : 0 ≤ C) (hb : ∀ t, ‖D t‖ ≤ C)
    {f : ℕ → α → ℝ} {g : α → ℝ} {G : ℕ → α → E} {H : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (hG : ∀ n, MemLp (G n) 2 μ) (hH : MemLp H 2 μ)
    (hs : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hv : Tendsto (fun n => ∫ x, ‖G n x - H x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖D (f n x) • G n x - D (g x) • H x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have herr := coefficient_error_tendsto hD hC hb hf hg hH hs
  have hcoeff n : MemLp (fun x => (D (f n x) - D (g x)) • H x) 2 μ := by
    apply bounded_smul_memLp
      ((hD.comp_aestronglyMeasurable (hf n)).sub (hD.comp_aestronglyMeasurable hg)) hH
    exact Eventually.of_forall fun x => (norm_sub_le _ _).trans
      (show ‖D (f n x)‖ + ‖D (g x)‖ ≤ 2 * C by linarith [hb (f n x), hb (g x)])
  have hprod n := bounded_smul_memLp (hD.comp_aestronglyMeasurable (hf n)) (hG n)
    (Eventually.of_forall fun x => hb (f n x))
  have htarget := bounded_smul_memLp (hD.comp_aestronglyMeasurable hg) hH
    (Eventually.of_forall fun x => hb (g x))
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (g := fun n => 2 * C ^ 2 * (∫ x, ‖G n x - H x‖ ^ 2 ∂μ) +
      2 * (∫ x, ‖(D (f n x) - D (g x)) • H x‖ ^ 2 ∂μ))
  · intro n
    have hi1 : Integrable (fun x => 2 * C ^ 2 * ‖G n x - H x‖ ^ 2) μ := by
      simpa only [Pi.sub_apply] using ((hG n).sub hH).norm.integrable_sq.const_mul (2 * C ^ 2)
    have hi2 : Integrable (fun x => 2 * ‖(D (f n x) - D (g x)) • H x‖ ^ 2) μ :=
      (hcoeff n).norm.integrable_sq.const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    apply integral_mono ((hprod n).sub htarget).norm.integrable_sq (hi1.add hi2)
    intro x
    change ‖D (f n x) • G n x - D (g x) • H x‖ ^ 2 ≤
      2 * C ^ 2 * ‖G n x - H x‖ ^ 2 + 2 * ‖(D (f n x) - D (g x)) • H x‖ ^ 2
    have he : D (f n x) • G n x - D (g x) • H x =
        D (f n x) • (G n x - H x) + (D (f n x) - D (g x)) • H x := by
      simp only [smul_sub, sub_smul]
      abel
    have hn : ‖D (f n x) • G n x - D (g x) • H x‖ ≤
        C * ‖G n x - H x‖ + ‖(D (f n x) - D (g x)) • H x‖ := by
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)) le_rfl
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
    nlinarith [sq_nonneg (C * ‖G n x - H x‖ - ‖(D (f n x) - D (g x)) • H x‖)]
  · simpa only [mul_zero, zero_add] using (hv.const_mul (2 * C ^ 2)).add (herr.const_mul 2)

end HotSpots.L2Composition
