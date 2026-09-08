import HotSpots.Foundations.UniformBallProbability

/-! The polar law of uniform probability on a ball, including its explicit radial density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Function
open scoped ENNReal

namespace HotSpots.Polar

def ballRadialProbability (d : ℕ) (R : ℝ) : Measure ℝ :=
  radialRealMeasure d (ballWeight d R)

theorem ballRadialProbability_isProbability {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (ballRadialProbability d R) := by
  let : IsProbabilityMeasure (volume.withDensity (fun x : Space d => ballWeight d R ‖x‖)) := by
    rw [← uniformBall_eq_radialDensity]
    exact uniformBall_isProbability d hR
  exact radialRealMeasure_isProbability hd (ballWeight_measurable d R)

theorem ballRadial_density {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    ballRadialProbability d R = (volume.restrict (Ioo (0 : ℝ) R)).withDensity
      (fun r => ENNReal.ofReal ((d : ℝ) * (R ^ d)⁻¹ * r ^ (d - 1))) := by
  rw [ballRadialProbability, radialRealMeasure_density d (ballWeight_measurable d R)]
  have he : (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * ballWeight d R r) =
      (Iio R).indicator (fun r => (ballMass d R)⁻¹ * ENNReal.ofReal (r ^ (d - 1))) := by
    funext r
    by_cases hr : r < R <;> simp [ballWeight, hr, mul_comm]
  rw [he, withDensity_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hs : Iio R ∩ Ioi (0 : ℝ) = Ioo 0 R := by ext r; simp [and_comm]
  rw [hs]
  have hp : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  change surfaceMass d • (volume.restrict (Ioo (0 : ℝ) R)).withDensity
    ((ballMass d R)⁻¹ • (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))) = _
  rw [withDensity_smul _ hp, smul_smul, ← withDensity_smul _ hp,
    ball_radial_coefficient hd hR]
  congr 1
  funext r
  change ENNReal.ofReal ((d : ℝ) * (R ^ d)⁻¹) * ENNReal.ofReal (r ^ (d - 1)) = _
  exact (ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) (inv_nonneg.mpr (pow_nonneg hR.le _)))).symm

theorem uniformBall_polar_map {d : ℕ} (hd : 0 < d) (R : ℝ) (ω₀ : UnitSphere d) :
    (uniformBall d R).map (coordinates ω₀) =
      (sphereProbability d).prod (ballRadialProbability d R) := by
  rw [uniformBall_eq_radialDensity]
  exact radial_coordinates_map hd ω₀ (ballWeight_measurable d R)

theorem uniformBall_polar_density {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (ω₀ : UnitSphere d) :
    (uniformBall d R).map (coordinates ω₀) = (sphereProbability d).prod
      ((volume.restrict (Ioo (0 : ℝ) R)).withDensity
        (fun r => ENNReal.ofReal ((d : ℝ) * (R ^ d)⁻¹ * r ^ (d - 1)))) := by
  rw [uniformBall_polar_map hd R ω₀, ballRadial_density hd hR]

end HotSpots.Polar
