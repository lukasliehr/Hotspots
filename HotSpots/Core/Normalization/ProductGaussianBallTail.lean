import HotSpots.Core.SpectralGap.ProductGaussianBallMass
import HotSpots.Core.Statistics.GaussianStatisticConcentration
import HotSpots.Core.ProductMixing.GaussianBallGeometry

/-! The radius-two-root-n ball has uniformly exponentially large mass for variances between one half and one. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped NNReal BigOperators
namespace HotSpots.ProductGaussian

theorem ou_ball_mass_error {n : ℕ} (hn : 0 < n) {v : ℝ≥0} (hv : v ∈ Icc (1 / 2) 1) :
    1 - (probability n v).real (GaussianBall.ouDomain n) ≤
      2 * Real.exp (-GaussianStatistics.concentrationRate 0 1 * n) := by
  have hdev := GaussianStatistics.empirical_statistic_deviation
    (show Measurable (fun _ : ℝ => (0 : ℝ)) from measurable_const) (M := 0) (by simp) hn
    (μ := probability n v) (v := fun _ => v) (fun _ => hv.1) (fun _ => hv.2)
    (X := fun i (y : Space n) => y i) (coordinate_measurable n) (independent n v) (coordinate_law n v)
    (by norm_num : (0 : ℝ) < 1) 0
  change (probability n v).real {y : Space n | 1 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
    ((y i) ^ 2 - ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v)|} ≤ _ at hdev
  simp_rw [CoreMass.gaussian_square_mean,
    CoreMass.centered_average hn (fun x : ℝ => x ^ 2) (v : ℝ)] at hdev
  have hsub : (GaussianBall.ouDomain n)ᶜ ⊆ {y : Space n | 1 ≤ |Empirical.average (fun x : ℝ => x ^ 2) y - (v : ℝ)|} := by
    intro y hy
    have hyR : 2 * Real.sqrt n ≤ ‖y‖ := by
      exact le_of_not_gt (fun h => hy (mem_ball_zero_iff.mpr h))
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnorm : 4 * (n : ℝ) ≤ ‖y‖ ^ 2 := by
      nlinarith [Real.sq_sqrt hnR.le, Real.sqrt_nonneg (n : ℝ), norm_nonneg y]
    have hav : Empirical.average (fun x : ℝ => x ^ 2) y = ‖y‖ ^ 2 / (n : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Empirical.average, div_eq_mul_inv, mul_comm]
    have hb : 4 ≤ Empirical.average (fun x : ℝ => x ^ 2) y := by
      rw [hav]
      exact (le_div_iff₀ hnR).mpr hnorm
    have hv1 : (v : ℝ) ≤ 1 := by exact_mod_cast hv.2
    exact (show 1 ≤ Empirical.average (fun x : ℝ => x ^ 2) y - (v : ℝ) by linarith).trans (le_abs_self _)
  have ht := (measureReal_mono hsub).trans hdev
  have hm := measureReal_union_le (μ := probability n v) (GaussianBall.ouDomain n) (GaussianBall.ouDomain n)ᶜ
  rw [union_compl_self, probReal_univ] at hm
  linarith

end HotSpots.ProductGaussian
