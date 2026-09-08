import HotSpots.Foundations.GaussianProductDensity

/-! The standard Gaussian density is the normalized radial exponential,
and its derivative is minus the position times the density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.StandardGaussian

theorem density_eq (d : ℕ) (x : Space d) :
    density d x = ((Real.sqrt (2 * Real.pi))⁻¹) ^ d * Real.exp (-‖x‖ ^ 2 / 2) := by
  unfold density piDensity gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]

theorem density_contDiff (d : ℕ) : ContDiff ℝ ∞ (density d) := by
  have he : density d = fun x : Space d =>
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ d * Real.exp (-‖x‖ ^ 2 / 2) := funext (density_eq d)
  rw [he]
  exact contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const 2).exp

theorem density_fderiv (d : ℕ) (x v : Space d) :
    fderiv ℝ (density d) x v = -(inner ℝ x v) * density d x := by
  have hq : HasFDerivAt (fun y : Space d => -‖y‖ ^ 2 / 2) (-(innerSL ℝ x)) x := by
    have hn : HasFDerivAt (fun y : Space d => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hh := hn.const_smul (-(1 / 2) : ℝ)
    have heq : (-(1 / 2) : ℝ) • (fun y : Space d => ‖y‖ ^ 2) =
        fun y : Space d => -‖y‖ ^ 2 / 2 := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hdeq : (-(1 / 2) : ℝ) • (2 • innerSL ℝ x) = -(innerSL ℝ x) := by
      ext w
      simp [smul_eq_mul]
    rw [heq, hdeq] at hh
    exact hh
  have hd := hq.exp.const_smul (((Real.sqrt (2 * Real.pi))⁻¹) ^ d)
  have he : density d = ((Real.sqrt (2 * Real.pi))⁻¹) ^ d •
      (fun y : Space d => Real.exp (-‖y‖ ^ 2 / 2)) := by
    funext y
    exact density_eq d y
  rw [he, hd.fderiv]
  simp only [smul_apply, neg_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

end HotSpots.StandardGaussian
