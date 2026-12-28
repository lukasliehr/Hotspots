import HotSpots.Heat.Approximation.ChangedStepPowers

/-! Equivalent-weight transport of any L2 operator with the exact comparison factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.BoundedWeight

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W V : BoundedWeight μ)

theorem changeL2_sandwich_bound {δ C : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (hC : 0 ≤ C) (f : Lp E 2 W.measure) (g : Lp E 2 V.measure)
    (hg : ‖g‖ ≤ C * ‖W.changeL2 V f‖) :
    ‖V.changeL2 W g‖ ≤ Real.sqrt ((1 + δ) / (1 - δ)) * C * ‖f‖ := by
  have hl := (W.changeL2_square_comparison V hδ hclose (V.changeL2 W g)).1
  rw [changeL2_inverse] at hl
  have hu := (W.changeL2_square_comparison V hδ hclose f).2
  have hmid : ‖g‖ ^ 2 ≤ C ^ 2 * ‖W.changeL2 V f‖ ^ 2 := by
    simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg g) (mul_nonneg hC (norm_nonneg _))).mpr hg
  have htop := hmid.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg C))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have he : (1 + δ) / (1 - δ) * C ^ 2 * ‖f‖ ^ 2 =
      ((1 + δ) * C ^ 2 * ‖f‖ ^ 2) / (1 - δ) := by ring
  rw [he]
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  nlinarith only [hl, htop]

def conjugateL2 (A : Lp E 2 V.measure →L[ℝ] Lp E 2 V.measure) :
    Lp E 2 W.measure →L[ℝ] Lp E 2 W.measure :=
  (V.changeL2 W).toContinuousLinearMap.comp (A.comp (W.changeL2 V).toContinuousLinearMap)

theorem conjugateL2_apply (A : Lp E 2 V.measure →L[ℝ] Lp E 2 V.measure) (f : Lp E 2 W.measure) :
    W.conjugateL2 V A f = V.changeL2 W (A (W.changeL2 V f)) := rfl

theorem conjugateL2_norm {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (A : Lp E 2 V.measure →L[ℝ] Lp E 2 V.measure) :
    ‖W.conjugateL2 V A‖ ≤ Real.sqrt ((1 + δ) / (1 - δ)) * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A))
  intro f
  exact W.changeL2_sandwich_bound V hδ hsmall hclose (norm_nonneg A) f _ (A.le_opNorm _)

theorem conjugateL2_sub (A B : Lp E 2 V.measure →L[ℝ] Lp E 2 V.measure) :
    W.conjugateL2 V (A - B) = W.conjugateL2 V A - W.conjugateL2 V B := by
  apply ContinuousLinearMap.ext
  intro f
  change V.changeL2 W (A (W.changeL2 V f) - B (W.changeL2 V f)) = _
  exact map_sub (V.changeL2 W) _ _

theorem conjugateL2_pow (A : Lp E 2 V.measure →L[ℝ] Lp E 2 V.measure) (N : ℕ) :
    W.conjugateL2 V (A ^ N) = W.conjugateL2 V A ^ N := by
  induction N with
  | zero =>
    apply ContinuousLinearMap.ext
    intro f
    change V.changeL2 W (W.changeL2 V f) = f
    exact W.changeL2_inverse V f
  | succ N ih =>
    rw [pow_succ', pow_succ' (W.conjugateL2 V A) N, ← ih]
    apply ContinuousLinearMap.ext
    intro f
    simp only [conjugateL2_apply, mul_apply_eq_comp, changeL2_inverse]

end HotSpots.BoundedWeight
