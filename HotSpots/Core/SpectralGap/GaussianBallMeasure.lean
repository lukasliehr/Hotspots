import HotSpots.Core.SpectralGap.RealDensityWeight
import HotSpots.Core.SpectralGap.RadialGaussianMeasure
import HotSpots.Gaussian.PolarRadialDensity

/-! A concrete bounded positive Gaussian weight on a ball. The normalizing
constant is expressed by the actual radial mass and sphere area. Its mass-one
property is proved from the polar law in the following module. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

namespace HotSpots.GaussianBall

def density (n : ℕ) (x : Space n) : ℝ := Real.exp (-(‖x‖ ^ 2))

def normalization (n : ℕ) (R : ℝ) : ℝ := Polar.surfaceMassReal n * RadialGaussian.mass n R

theorem normalization_pos {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    0 < normalization n R := mul_pos (Polar.surfaceMassReal_pos hn) (RadialGaussian.mass_pos n hR)

theorem density_continuous (n : ℕ) : Continuous (density n) := by
  unfold density
  fun_prop

theorem density_pos (n : ℕ) (x : Space n) : 0 < density n x := Real.exp_pos _

theorem density_le_one (n : ℕ) (x : Space n) : density n x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (sq_nonneg _)

theorem density_lower (n : ℕ) {R : ℝ} {x : Space n}
    (hx : x ∈ ball (0 : Space n) R) : Real.exp (-(R ^ 2)) ≤ density n x := by
  have hnorm : ‖x‖ ≤ R := (show ‖x‖ < R by simpa only [mem_ball, dist_zero_right] using hx).le
  apply Real.exp_le_exp.mpr
  have hs := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
  linarith

def normalizedDensity (n : ℕ) (R : ℝ) (x : Space n) : ℝ :=
  (normalization n R)⁻¹ * density n x

theorem normalizedDensity_continuous (n : ℕ) (R : ℝ) : Continuous (normalizedDensity n R) :=
  continuous_const.mul (density_continuous n)

def weight (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    WeightedSobolev.Weight (ball (0 : Space n) R) :=
  WeightedSobolev.continuousDensityWeight measurableSet_ball (normalizedDensity n R)
    (normalizedDensity_continuous n R).continuousOn
    (mul_pos (inv_pos.mpr (normalization_pos hn hR)) (Real.exp_pos (-(R ^ 2))))
    (fun x hx => mul_le_mul_of_nonneg_left (density_lower n hx) (inv_pos.mpr (normalization_pos hn hR)).le)
    (fun x _ => by
      change (normalization n R)⁻¹ * density n x ≤ (normalization n R)⁻¹
      simpa using mul_le_mul_of_nonneg_left (density_le_one n x) (inv_pos.mpr (normalization_pos hn hR)).le)

def probability (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) : Measure (Space n) :=
  (weight n hn hR).measure

theorem probability_eq_density (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    probability n hn hR = (volume.restrict (ball (0 : Space n) R)).withDensity
      (fun x => ENNReal.ofReal (normalizedDensity n R x)) := rfl

def radialWeight (n : ℕ) (R : ℝ) : ℝ → ℝ≥0∞ :=
  (Iio R).indicator (fun r => ENNReal.ofReal ((normalization n R)⁻¹ * Real.exp (-(r ^ 2))))

theorem radialWeight_measurable (n : ℕ) (R : ℝ) : Measurable (radialWeight n R) := by
  apply Measurable.indicator _ measurableSet_Iio
  fun_prop

theorem probability_eq_radialDensity (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    probability n hn hR = volume.withDensity (fun x : Space n => radialWeight n R ‖x‖) := by
  have he : (fun x : Space n => radialWeight n R ‖x‖) =
      (ball (0 : Space n) R).indicator (fun x => ENNReal.ofReal (normalizedDensity n R x)) := by
    funext x
    by_cases hx : ‖x‖ < R <;> simp [radialWeight, mem_ball, dist_zero_right, hx, normalizedDensity, density]
  rw [he, withDensity_indicator measurableSet_ball, probability_eq_density]

end HotSpots.GaussianBall
