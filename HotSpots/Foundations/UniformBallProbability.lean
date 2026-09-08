import HotSpots.Foundations.PolarRadialDensity

/-! Uniform ball probability as an actual normalized restriction of volume. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Function
open scoped ENNReal

namespace HotSpots.Polar

def ballMass (d : ℕ) (R : ℝ) : ℝ≥0∞ := volume (ball (0 : Space d) R)

def ballMassReal (d : ℕ) (R : ℝ) : ℝ := unitBallVolume d * R ^ d

theorem ballMass_ne_zero (d : ℕ) {R : ℝ} (hR : 0 < R) : ballMass d R ≠ 0 :=
  (isOpen_ball.measure_pos volume (nonempty_ball.mpr hR)).ne'

theorem ballMass_ne_top (d : ℕ) (R : ℝ) : ballMass d R ≠ ∞ :=
  (isBounded_ball.measure_lt_top (μ := volume)).ne

theorem ballMassReal_pos (d : ℕ) {R : ℝ} (hR : 0 < R) : 0 < ballMassReal d R :=
  mul_pos (unitBallVolume_pos d) (pow_pos hR _)

theorem ballMass_eq (d : ℕ) {R : ℝ} (hR : 0 < R) :
    ballMass d R = ENNReal.ofReal (ballMassReal d R) := by
  rw [ballMass, Measure.addHaar_ball_of_pos volume (0 : Space d) hR,
    ← ofReal_measureReal (μ := volume) (s := ball (0 : Space d) 1)]
  rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
  congr 1
  simp only [ballMassReal, unitBallVolume, Space, finrank_euclideanSpace_fin, mul_comm]

def uniformBall (d : ℕ) (R : ℝ) : Measure (Space d) :=
  (ballMass d R)⁻¹ • volume.restrict (ball (0 : Space d) R)

theorem uniformBall_isProbability (d : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformBall d R) := by
  constructor
  change (ballMass d R)⁻¹ * (volume.restrict (ball (0 : Space d) R)) univ = 1
  rw [Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (ballMass_ne_zero d hR) (ballMass_ne_top d R)

def ballWeight (d : ℕ) (R : ℝ) : ℝ → ℝ≥0∞ := (Iio R).indicator (fun _ => (ballMass d R)⁻¹)

theorem ballWeight_measurable (d : ℕ) (R : ℝ) : Measurable (ballWeight d R) :=
  measurable_const.indicator measurableSet_Iio

theorem uniformBall_eq_radialDensity (d : ℕ) (R : ℝ) :
    uniformBall d R = volume.withDensity (fun x : Space d => ballWeight d R ‖x‖) := by
  have he : (fun x : Space d => ballWeight d R ‖x‖) =
      (ball (0 : Space d) R).indicator (fun _ => (ballMass d R)⁻¹) := by
    funext x
    by_cases hx : ‖x‖ < R <;> simp [ballWeight, mem_ball, dist_zero_right, hx]
  rw [he, withDensity_indicator measurableSet_ball, withDensity_const]
  rfl

theorem ball_radial_coefficient {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    surfaceMass d * (ballMass d R)⁻¹ = ENNReal.ofReal ((d : ℝ) * (R ^ d)⁻¹) := by
  rw [surfaceMass_eq, ballMass_eq d hR,
    ← ENNReal.ofReal_inv_of_pos (ballMassReal_pos d hR),
    ← ENNReal.ofReal_mul (surfaceMassReal_pos hd).le]
  congr 1
  unfold surfaceMassReal ballMassReal
  field_simp [(unitBallVolume_pos d).ne', (pow_pos hR d).ne']

end HotSpots.Polar
