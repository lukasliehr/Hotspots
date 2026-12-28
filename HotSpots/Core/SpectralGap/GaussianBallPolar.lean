import HotSpots.Core.SpectralGap.GaussianBallMeasure
import HotSpots.Gaussian.SpherePoincare

/-! The concrete Gaussian ball measure has exactly the product of the normalized
sphere measure and the already constructed radial Gaussian probability. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

namespace HotSpots.GaussianBall

theorem radialRealMeasure_eq_probability (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    Polar.radialRealMeasure n (radialWeight n R) = RadialGaussian.probability n hR := by
  rw [Polar.radialRealMeasure_density n (radialWeight_measurable n R)]
  have he : (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * radialWeight n R r) =
      (Iio R).indicator (fun r => ENNReal.ofReal ((normalization n R)⁻¹ * Real.exp (-(r ^ 2))) *
        ENNReal.ofReal (r ^ (n - 1))) := by
    funext r
    by_cases hr : r < R <;> simp [radialWeight, hr, mul_comm]
  rw [he, withDensity_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hs : Iio R ∩ Ioi (0 : ℝ) = Ioo 0 R := by ext r; simp [and_comm]
  rw [hs]
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal ((normalization n R)⁻¹ * Real.exp (-(r ^ 2))) *
      ENNReal.ofReal (r ^ (n - 1))) := by fun_prop
  rw [← withDensity_smul _ hm, Polar.surfaceMass_eq]
  congr 1
  funext r
  change ENNReal.ofReal (Polar.surfaceMassReal n) *
    (ENNReal.ofReal ((normalization n R)⁻¹ * Real.exp (-(r ^ 2))) * ENNReal.ofReal (r ^ (n - 1))) =
      ENNReal.ofReal (RadialGaussian.normalizedDensity n R r)
  rw [← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr (normalization_pos hn hR)).le (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Polar.surfaceMassReal_pos hn).le]
  congr 1
  unfold normalization RadialGaussian.normalizedDensity RadialGaussian.density
  field_simp [(Polar.surfaceMassReal_pos hn).ne', (RadialGaussian.mass_pos n hR).ne']

theorem polar_map (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) (u₀ : Polar.UnitSphere n) :
    (probability n hn hR).map (Polar.coordinates u₀) =
      (Polar.sphereProbability n).prod (RadialGaussian.probability n hR) := by
  rw [probability_eq_radialDensity, Polar.radial_coordinates_map hn u₀ (radialWeight_measurable n R),
    radialRealMeasure_eq_probability n hn hR]

instance probability_isProbability (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (probability n hn hR) := by
  let : IsProbabilityMeasure (Polar.sphereProbability n) := Polar.sphereProbability_isProbability hn
  have hh := congrArg (fun μ : Measure (Polar.UnitSphere n × ℝ) => μ univ)
    (polar_map n hn hR (Polar.baseDirection hn))
  rw [Measure.map_apply (Polar.coordinates_measurable _ ) MeasurableSet.univ, preimage_univ,
    measure_univ (μ := (Polar.sphereProbability n).prod (RadialGaussian.probability n hR))] at hh
  exact ⟨hh⟩

instance weight_isProbability (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (weight n hn hR).measure := probability_isProbability n hn hR

def point (n : ℕ) (z : Polar.UnitSphere n × ℝ) : Space n := z.2 • (z.1 : Space n)

theorem point_continuous (n : ℕ) : Continuous (point n) := by unfold point; fun_prop

theorem point_coordinates {n : ℕ} (u₀ : Polar.UnitSphere n) :
    point n ∘ Polar.coordinates u₀ = id := by
  funext x
  exact SphereAnalysis.norm_smul_direction u₀ x

theorem point_map (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    ((Polar.sphereProbability n).prod (RadialGaussian.probability n hR)).map (point n) =
      probability n hn hR := by
  rw [← polar_map n hn hR (Polar.baseDirection hn),
    Measure.map_map (point_continuous n).measurable (Polar.coordinates_measurable _),
    point_coordinates, Measure.map_id]

theorem point_measurePreserving (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    MeasurePreserving (point n) ((Polar.sphereProbability n).prod (RadialGaussian.probability n hR))
      (probability n hn hR) := ⟨(point_continuous n).measurable, point_map n hn hR⟩

theorem probability_absolutelyContinuous (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    probability n hn hR ≪ volume.restrict (ball (0 : Space n) R) := by
  rw [probability_eq_density]
  exact withDensity_absolutelyContinuous _ _

theorem ae_mem_ball (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂probability n hn hR, x ∈ ball (0 : Space n) R :=
  (ae_restrict_mem measurableSet_ball).filter_mono (probability_absolutelyContinuous n hn hR).ae_le

end HotSpots.GaussianBall
