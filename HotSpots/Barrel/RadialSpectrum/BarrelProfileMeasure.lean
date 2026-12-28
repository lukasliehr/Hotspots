import HotSpots.Barrel.RadialSpectrum.BarrelPhysicalRadius
import HotSpots.Barrel.RadialSpectrum.BarrelRadialMoments
import HotSpots.Barrel.RadialSpectrum.MeasureProbabilityNormalize

/-! The normalized base-times-beta law follows from the actual radial
Jacobian. In particular the sphere factor and the factor p cancel. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

theorem beta_eq_unitRadial {p : ℕ} (hp : 0 < p) :
    beta p = ENNReal.ofReal (p : ℝ) • MeasureTransport.unitRadial p := by
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (p - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [beta_density hp, MeasureTransport.unitRadial, ← withDensity_smul _ hm]
  congr 1
  funext s
  exact ENNReal.ofReal_mul (Nat.cast_nonneg p)

theorem unitRadial_eq_beta {p : ℕ} (hp : 0 < p) :
    MeasureTransport.unitRadial p = (ENNReal.ofReal (p : ℝ))⁻¹ • beta p := by
  rw [beta_eq_unitRadial hp, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (Nat.cast_pos.mpr hp))
      ENNReal.ofReal_ne_top, one_smul]

def profileBaseMeasure {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : Measure (Space k) :=
  (volume.restrict D).withDensity (fun x => w x * ENNReal.ofReal (R x ^ p))

instance profileBaseMeasure_sFinite {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : SFinite (profileBaseMeasure p D R w) := by
  unfold profileBaseMeasure
  infer_instance

def profileBaseProbability {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : Measure (Space k) :=
  (profileBaseMeasure p D R w univ)⁻¹ • profileBaseMeasure p D R w

def profileCoefficient (p : ℕ) : ℝ≥0∞ := Polar.surfaceMass p * (ENNReal.ofReal (p : ℝ))⁻¹

instance profileBaseProbability_sFinite {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ)
    (w : Space k → ℝ≥0∞) : SFinite (profileBaseProbability p D R w) := by
  unfold profileBaseProbability
  infer_instance

theorem profileCoefficient_ne_zero {p : ℕ} (hp : 0 < p) : profileCoefficient p ≠ 0 := by
  exact mul_ne_zero (Polar.surfaceMass_ne_zero hp) (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

theorem profileCoefficient_ne_top {p : ℕ} (hp : 0 < p) : profileCoefficient p ≠ ∞ := by
  exact ENNReal.mul_ne_top (Polar.surfaceMass_ne_top p)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (Nat.cast_pos.mpr hp)))

theorem profileScale_preserving {k p : ℕ} (hp : 0 < p) (D : Set (Space k))
    {R : Space k → ℝ} (hR : Measurable R) (hpos : ∀ x, 0 < R x)
    {w : Space k → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving (MeasureTransport.fiberScale R)
      (profileCoefficient p • ((profileBaseMeasure p D R w).prod (beta p)))
      (realPhysicalMeasure p D R w) := by
  let : NeZero p := ⟨hp.ne'⟩
  have h := (MeasureTransport.fiberScale_radial_preserving (volume.restrict D) hp hR hpos hw).smul_measure
    (Polar.surfaceMass p)
  rw [unitRadial_eq_beta hp, Measure.prod_smul_right, smul_smul] at h
  exact h

theorem profileScale_normalized_preserving {k p : ℕ} (hp : 0 < p) (D : Set (Space k))
    {R : Space k → ℝ} (hR : Measurable R) (hpos : ∀ x, 0 < R x)
    {w : Space k → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving (MeasureTransport.fiberScale R)
      ((profileBaseProbability p D R w).prod (beta p))
      ((realPhysicalMeasure p D R w univ)⁻¹ • realPhysicalMeasure p D R w) := by
  let : NeZero p := ⟨hp.ne'⟩
  have h := MeasureProbability.preserving_normalized (profileScale_preserving hp D hR hpos hw)
  rw [MeasureProbability.normalize_smul _ (profileCoefficient_ne_zero hp) (profileCoefficient_ne_top hp),
    MeasureProbability.normalize_prod_probability] at h
  exact h

end HotSpots.Barrel
