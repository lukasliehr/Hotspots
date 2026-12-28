import HotSpots.Sobolev.WeakGradient.SmoothGradient
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! The actual standard Gaussian law, its rotation invariance and finite moments. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace HotSpots.StandardGaussian

abbrev probability (d : ℕ) : Measure (Space d) := stdGaussian (Space d)

theorem norm_pow_integrable (d N : ℕ) :
    Integrable (fun x : Space d => ‖x‖ ^ N) (probability d) := by
  simpa using (IsGaussian.memLp_id (probability d) (N : ℝ≥0∞) (by simp)).integrable_norm_pow'

theorem polynomial_bound_integrable {d N : ℕ} {C : ℝ} {f : Space d → ℝ}
    (hm : AEStronglyMeasurable f (probability d))
    (hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ N) : Integrable f (probability d) := by
  have hN : MemLp (fun x : Space d => 1 + ‖x‖) (N : ℝ≥0∞) (probability d) :=
    (memLp_const (1 : ℝ)).add (IsGaussian.memLp_id (probability d) (N : ℝ≥0∞) (by simp)).norm
  have hi : Integrable (fun x : Space d => (1 + ‖x‖) ^ N) (probability d) := by
    convert hN.integrable_norm_pow' using 1
    funext x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖)]
  exact (hi.const_mul C).mono' hm (Eventually.of_forall hb)

theorem rotation_map (d : ℕ) (t : ℝ) :
    ((probability d).prod (probability d)).map (ContinuousLinearMap.rotation t) =
      (probability d).prod (probability d) :=
  IsGaussian.map_rotation_eq_self (by simp) t

def rotatedFirst (d : ℕ) (t : ℝ) (z : Space d × Space d) : Space d :=
  Real.cos t • z.1 + Real.sin t • z.2

theorem rotatedFirst_map (d : ℕ) (t : ℝ) :
    ((probability d).prod (probability d)).map (rotatedFirst d t) = probability d := by
  have he : rotatedFirst d t = Prod.fst ∘ (ContinuousLinearMap.rotation t : Space d × Space d →L[ℝ] _) := rfl
  rw [he]
  have hm : Measurable (ContinuousLinearMap.rotation t : Space d × Space d →L[ℝ] Space d × Space d) :=
    (ContinuousLinearMap.rotation (E := Space d) t).measurable
  rw [← Measure.map_map measurable_fst hm, rotation_map]
  exact measurePreserving_fst.map_eq

theorem product_norm_sum_pow_integrable (d N : ℕ) :
    Integrable (fun z : Space d × Space d => (‖z.1‖ + ‖z.2‖) ^ N)
      ((probability d).prod (probability d)) := by
  have hi := IsGaussian.memLp_id ((probability d).prod (probability d)) (N : ℝ≥0∞) (by simp)
  have hh : MemLp (fun z : Space d × Space d => ‖z.1‖ + ‖z.2‖) (N : ℝ≥0∞)
      ((probability d).prod (probability d)) := hi.fst.norm.add hi.snd.norm
  convert hh.integrable_norm_pow' using 1
  funext z
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem inner_square_integral (d : ℕ) (v : Space d) :
    (∫ x, (inner ℝ v x) ^ 2 ∂probability d) = ‖v‖ ^ 2 := by
  have h := covarianceBilin_apply (μ := probability d) IsGaussian.memLp_two_id v v
  rw [covarianceBilin_stdGaussian] at h
  have hz : (∫ x : Space d, id x ∂probability d) = 0 := integral_id_stdGaussian
  change inner ℝ v v = ∫ z, inner ℝ v (z - ∫ x, id x ∂probability d) *
    inner ℝ v (z - ∫ x, id x ∂probability d) ∂probability d at h
  simpa only [hz, sub_zero, real_inner_self_eq_norm_sq, ← sq] using h.symm

theorem second_moment (d : ℕ) :
    (∫ x : Space d, ‖x‖ ^ 2 ∂probability d) = (d : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hi (i : Fin d) : Integrable (fun x : Space d => (inner ℝ (b i) x) ^ 2) (probability d) :=
    ((innerSL ℝ (b i)).comp_memLp' (IsGaussian.memLp_two_id (μ := probability d))).integrable_sq
  calc
    _ = ∫ x : Space d, ∑ i : Fin d, (inner ℝ (b i) x) ^ 2 ∂probability d := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (b.sum_sq_inner_right x).symm
    _ = ∑ i : Fin d, ∫ x : Space d, (inner ℝ (b i) x) ^ 2 ∂probability d :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = (d : ℝ) := by simp only [inner_square_integral, b.norm_eq_one, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem product_polynomial_integrable (d : ℕ) (P : Polynomial ℝ) :
    Integrable (fun z : Space d × Space d => P.eval (‖z.1‖ + ‖z.2‖))
      ((probability d).prod (probability d)) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  apply integrable_finsetSum
  intro i _
  exact (product_norm_sum_pow_integrable d i).const_mul _

end HotSpots.StandardGaussian
