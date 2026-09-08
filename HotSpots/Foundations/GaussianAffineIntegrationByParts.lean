import HotSpots.Foundations.GaussianLipschitzGrowth

/-! Gaussian integration by parts for an affine sample of a C1 Lipschitz function.
This form allows a moving Gaussian frame to avoid differentiating its gradient.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.StandardGaussian

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem affine_sample_fderiv (hf : Differentiable ℝ f) (a b : ℝ) (x y v : Space d) :
    fderiv ℝ (fun y => f (a • x + b • y)) y v = b * fderiv ℝ f (a • x + b • y) v := by
  have ha : HasFDerivAt (fun y : Space d => a • x + b • y)
      (b • ContinuousLinearMap.id ℝ (Space d)) y :=
    ((hasFDerivAt_id y).const_smul b).const_add (a • x)
  have hh := (hf (a • x + b • y)).hasFDerivAt.comp y ha
  change fderiv ℝ (f ∘ (fun y : Space d => a • x + b • y)) y v = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

theorem affine_sample_growth (hf : LipschitzWith L f) (a b : ℝ) (x : Space d) :
    HasPolynomialGrowth (fun y => f (a • x + b • y)) := by
  let A := ‖f 0‖ + (L : ℝ) * (|a| * ‖x‖)
  let B := (L : ℝ) * |b|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A + B, add_nonneg hA hB, 1, fun y => ?_⟩
  have hh : ‖f (a • x + b • y)‖ ≤ A + B * ‖y‖ := by
    calc
      _ ≤ ‖f 0‖ + (L : ℝ) * ‖a • x + b • y‖ := lipschitz_growth hf _
      _ ≤ ‖f 0‖ + (L : ℝ) * (|a| * ‖x‖ + |b| * ‖y‖) := by
        gcongr
        exact norm_affine_sample_le a b x y
      _ = A + B * ‖y‖ := by dsimp [A, B]; ring
  rw [pow_one]
  nlinarith [norm_nonneg y]

theorem affine_integration_by_parts (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f)
    (a b : ℝ) (x v : Space d) :
    (∫ y, inner ℝ y v * f (a • x + b • y) ∂probability d) =
      b * ∫ y, fderiv ℝ f (a • x + b • y) v ∂probability d := by
  have hd := hf.differentiable one_ne_zero
  have hH : ContDiff ℝ 1 (fun y => f (a • x + b • y)) := hf.comp (by fun_prop)
  have hDP : HasPolynomialGrowth
      (fun y => fderiv ℝ (fun y => f (a • x + b • y)) y v) := by
    refine ⟨|b| * (L : ℝ) * ‖v‖, by positivity, 0, fun y => ?_⟩
    change ‖fderiv ℝ (fun y : Space d => f (a • x + b • y)) y v‖ ≤ _
    rw [affine_sample_fderiv hd, pow_zero, mul_one, norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ |b| * ((L : ℝ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (lipschitz_fderiv_bound hL _ v) (abs_nonneg b)
      _ = _ := by ring
  have hi := integration_by_parts hH v (affine_sample_growth hL a b x) hDP
  rw [hi, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => affine_sample_fderiv hd a b x y v

end HotSpots.StandardGaussian
