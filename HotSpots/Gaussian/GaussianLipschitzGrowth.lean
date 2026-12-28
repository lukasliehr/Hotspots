import HotSpots.Gaussian.GaussianRotation
import HotSpots.Sobolev.Approximation.LipschitzWeakGradient

/-! Polynomial domination for Lipschitz functions on Gaussian spaces. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal

namespace HotSpots.StandardGaussian

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem lipschitz_growth (hf : LipschitzWith L f) (x : Space d) :
    ‖f x‖ ≤ ‖f 0‖ + (L : ℝ) * ‖x‖ := by
  have h := hf.dist_le_mul x 0
  rw [dist_eq_norm, dist_zero_right] at h
  calc
    ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by congr 1; ring
    _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + (L : ℝ) * ‖x‖ := by gcongr

theorem lipschitz_polynomial_growth (hf : LipschitzWith L f) : HasPolynomialGrowth f := by
  refine ⟨‖f 0‖ + (L : ℝ), by positivity, 1, fun x => ?_⟩
  have h := lipschitz_growth hf x
  rw [pow_one]
  nlinarith [norm_nonneg (f 0), norm_nonneg x, L.coe_nonneg]

theorem lipschitz_fderiv_bound (hf : LipschitzWith L f) (x v : Space d) :
    ‖fderiv ℝ f x v‖ ≤ (L : ℝ) * ‖v‖ :=
  ((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))

theorem product_polynomial_bound_integrable {N : ℕ} {C : ℝ}
    {F : Space d × Space d → ℝ}
    (hm : AEStronglyMeasurable F ((probability d).prod (probability d)))
    (hb : ∀ z, ‖F z‖ ≤ C * (1 + (‖z.1‖ + ‖z.2‖)) ^ N) :
    Integrable F ((probability d).prod (probability d)) := by
  have hi := IsGaussian.memLp_id ((probability d).prod (probability d)) (N : ℝ≥0∞) (by simp)
  have hh : MemLp (fun z : Space d × Space d => 1 + (‖z.1‖ + ‖z.2‖)) (N : ℝ≥0∞)
      ((probability d).prod (probability d)) :=
    (memLp_const (1 : ℝ)).add (hi.fst.norm.add hi.snd.norm)
  have hpow : Integrable (fun z : Space d × Space d => (1 + (‖z.1‖ + ‖z.2‖)) ^ N)
      ((probability d).prod (probability d)) := by
    convert hh.integrable_norm_pow' using 1
    funext z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + (‖z.1‖ + ‖z.2‖))]
  exact (hpow.const_mul C).mono' hm (Eventually.of_forall hb)

theorem norm_affine_sample_le (a b : ℝ) (x y : Space d) :
    ‖a • x + b • y‖ ≤ |a| * ‖x‖ + |b| * ‖y‖ := by
  simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (a • x) (b • y)

theorem norm_rotatedFirst_le (t : ℝ) (z : Space d × Space d) :
    ‖rotatedFirst d t z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  apply (norm_affine_sample_le (Real.cos t) (Real.sin t) z.1 z.2).trans
  exact add_le_add
    (by simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (norm_nonneg z.1))
    (by simpa using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (norm_nonneg z.2))

end HotSpots.StandardGaussian
