import HotSpots.Core.SpectralGap.L2Covariance

/-! Cauchy--Schwarz for an actual scalar-times-vector integral, with all
integrability derived from the two L2 hypotheses. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteMean

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem integral_smul_sq_le {a : α → ℝ} {G : α → E} (ha : MemLp a 2 μ) (hG : MemLp G 2 μ) :
    ‖∫ x, a x • G x ∂μ‖ ^ 2 ≤ (∫ x, (a x) ^ 2 ∂μ) * (∫ x, ‖G x‖ ^ 2 ∂μ) := by
  have hi : Integrable (fun x => a x • G x) μ := by
    apply (ha.norm.integrable_mul hG.norm).mono' (ha.aestronglyMeasurable.smul hG.aestronglyMeasurable)
    exact Eventually.of_forall fun x => le_of_eq (norm_smul (a x) (G x))
  let I := ∫ x, a x • G x ∂μ
  change ‖I‖ ^ 2 ≤ _
  by_cases hI : I = 0
  · rw [hI, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  let v := ‖I‖⁻¹ • I
  have hn : ‖I‖ ≠ 0 := norm_ne_zero_iff.mpr hI
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  have hp : (∫ x, a x * inner ℝ v (G x) ∂μ) = ‖I‖ := by
    calc
      _ = ∫ x, inner ℝ v (a x • G x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => (real_inner_smul_right _ _ _).symm
      _ = inner ℝ v I := integral_inner hi v
      _ = ‖I‖ := by
        dsimp [v]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
          inv_mul_cancel₀ hn, one_mul]
  have hpair : MemLp (fun x => inner ℝ v (G x)) 2 μ := (innerSL ℝ v).comp_memLp' hG
  have hq : (∫ x, (inner ℝ v (G x)) ^ 2 ∂μ) ≤ ∫ x, ‖G x‖ ^ 2 ∂μ := by
    apply integral_mono hpair.integrable_sq hG.norm.integrable_sq
    intro x
    have hh := real_inner_mul_inner_self_le v (G x)
    simpa only [real_inner_self_eq_norm_sq, hv, one_pow, one_mul, ← pow_two] using hh
  have hh := integral_mul_sq_le ha hpair
  rw [hp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hq (integral_nonneg fun _ => sq_nonneg _))

end HotSpots.FiniteMean
