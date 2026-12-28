import HotSpots.Definitions
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The normalized sphere measure, with its exact positive normalization. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped ENNReal

namespace HotSpots.Polar

abbrev UnitSphere (d : ℕ) := sphere (0 : Space d) 1
abbrev PositiveRadius := Ioi (0 : ℝ)

def baseDirection {d : ℕ} (hd : 0 < d) : UnitSphere d :=
  ⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one _⟩

def unitBallVolume (d : ℕ) : ℝ := volume.real (ball (0 : Space d) 1)

def surfaceMass (d : ℕ) : ℝ≥0∞ := (volume : Measure (Space d)).toSphere univ

def surfaceMassReal (d : ℕ) : ℝ := (d : ℝ) * unitBallVolume d

theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
    (isBounded_ball.measure_lt_top (μ := volume)).ne

theorem surfaceMassReal_pos {d : ℕ} (hd : 0 < d) : 0 < surfaceMassReal d :=
  mul_pos (Nat.cast_pos.mpr hd) (unitBallVolume_pos d)

theorem surfaceMass_eq (d : ℕ) : surfaceMass d = ENNReal.ofReal (surfaceMassReal d) := by
  rw [surfaceMass, ← ofReal_measureReal, Measure.toSphere_real_apply_univ]
  simp only [surfaceMassReal, unitBallVolume, Space, finrank_euclideanSpace_fin]

theorem surfaceMass_ne_zero {d : ℕ} (hd : 0 < d) : surfaceMass d ≠ 0 := by
  rw [surfaceMass_eq]
  exact (ENNReal.ofReal_pos.mpr (surfaceMassReal_pos hd)).ne'

theorem surfaceMass_ne_top (d : ℕ) : surfaceMass d ≠ ∞ := by
  rw [surfaceMass_eq]
  exact ENNReal.ofReal_ne_top

def sphereProbability (d : ℕ) : Measure (UnitSphere d) :=
  (surfaceMass d)⁻¹ • (volume : Measure (Space d)).toSphere

instance sphereProbability_sFinite (d : ℕ) : SFinite (sphereProbability d) := by
  unfold sphereProbability
  infer_instance

theorem sphereProbability_isProbability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (sphereProbability d) := by
  constructor
  change (surfaceMass d)⁻¹ * surfaceMass d = 1
  exact ENNReal.inv_mul_cancel (surfaceMass_ne_zero hd) (surfaceMass_ne_top d)

theorem sphereProbability_normalization {d : ℕ} (hd : 0 < d) :
    sphereProbability d = ENNReal.ofReal ((surfaceMassReal d)⁻¹) •
      (volume : Measure (Space d)).toSphere := by
  rw [sphereProbability, surfaceMass_eq, ENNReal.ofReal_inv_of_pos]
  exact surfaceMassReal_pos hd

theorem sphereMeasure_eq {d : ℕ} (hd : 0 < d) :
    (volume : Measure (Space d)).toSphere = surfaceMass d • sphereProbability d := by
  rw [sphereProbability, smul_smul, ENNReal.mul_inv_cancel (surfaceMass_ne_zero hd) (surfaceMass_ne_top d), one_smul]

end HotSpots.Polar
