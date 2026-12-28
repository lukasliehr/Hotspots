import HotSpots.Barrel.Geometry.BarrelRadius
import HotSpots.Barrel.Geometry.BarrelFiberVolume
import HotSpots.Barrel.Geometry.MeasureProbabilityMap

/-! The uniform barrel's actual marginal is the normalized polynomial
density: the unit-ball volume and radial scale cancel exactly. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

def uniformProbability {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ) :
    Measure (Space (k + p)) :=
  (volume (domain p D R))⁻¹ • volume.restrict (domain p D R)

theorem uniformProbability_isProbability {k : ℕ} (p : ℕ) {D : Set (Space k)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hn : D.Nonempty)
    {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x) : IsProbabilityMeasure (uniformProbability p D R) := by
  constructor
  rw [uniformProbability, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    ((domain_open p ho hR).measure_pos volume (domain_nonempty p hn hpos)).ne'
    (domain_bounded p hb hR).measure_lt_top.ne

variable {k : ℕ} {D : Set (Space k)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hn : D.Nonempty) {V : Space k → ℝ} (hV : ContinuousOn V (closure D))
  {M : ℝ} (hbound : ∀ x ∈ closure D, 0 ≤ V x ∧ V x ≤ M)
  {p : ℕ} (hp : 0 < p) (hMp : 2 * M < (p : ℝ)) {T : ℝ} (hT : 0 < T)

include ho hn hV hbound hp hMp hT in
theorem radius_fiber_volume_scaled :
    Measure.map (fun z : Space (k + p) => (coordinates k p z).1)
      (volume.restrict (domain p D (radius p T V))) =
    ENNReal.ofReal (Polar.unitBallVolume p * Real.sqrt (2 * T * p) ^ p) •
      (volume.restrict D).withDensity (fun x => ENNReal.ofReal (polynomialWeight p V x)) := by
  have hM := potential_upper_nonneg hn hbound
  rw [domain_fiber_volume p ho (radius_continuousOn p T hV)
    (fun x hx => radius_pos hp hT hM hMp (hbound x hx).2)]
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  apply Eventually.of_forall
  intro x
  change ENNReal.ofReal (Polar.unitBallVolume p * radius p T V x ^ p) =
    ENNReal.ofReal (Polar.unitBallVolume p * Real.sqrt (2 * T * p) ^ p) *
      ENNReal.ofReal (polynomialWeight p V x)
  rw [← ENNReal.ofReal_mul (mul_nonneg (Polar.unitBallVolume_pos p).le
    (pow_nonneg (Real.sqrt_nonneg _) p))]
  congr 1
  simp only [radius, polynomialWeight, mul_pow, mul_assoc]

include ho hb hn hV hbound hp hMp hT in
theorem uniform_radius_marginal :
    Measure.map (fun z : Space (k + p) => (coordinates k p z).1)
      (uniformProbability p D (radius p T V)) =
    (volume.restrict D).withDensity
      (fun x => ENNReal.ofReal (polynomialWeight p V x / ∫ y in D, polynomialWeight p V y)) := by
  let := WeightedSobolev.bounded_domain_finite hb
  have hM := potential_upper_nonneg hn hbound
  have hpw := polynomialWeight_continuousOn p hV
  have hpp : ∀ x ∈ closure D, 0 < polynomialWeight p V x :=
    fun x hx => polynomialWeight_pos hp (hbound x hx).2 hMp hM
  let W := WeightedSobolev.compactPositiveWeight ho.measurableSet hb.isCompact_closure hn
    (polynomialWeight p V) hpw hpp
  have hW : W.measure = (volume.restrict D).withDensity (fun x => ENNReal.ofReal (polynomialWeight p V x)) := rfl
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hc : 0 < Polar.unitBallVolume p * Real.sqrt (2 * T * p) ^ p :=
    mul_pos (Polar.unitBallVolume_pos p) (pow_pos (Real.sqrt_pos.mpr (by positivity)) p)
  have hmap := MeasureProbability.map_normalized_of_scaled
    (volume.restrict (domain p D (radius p T V))) W.measure
    (measurable_fst.comp (coordinates k p).continuous.measurable)
    (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top
    (by rw [hW]; exact radius_fiber_volume_scaled ho hn hV hbound hp hMp hT)
  have hmap' : Measure.map (fun z : Space (k + p) => (coordinates k p z).1)
      (uniformProbability p D (radius p T V)) = (W.measure univ)⁻¹ • W.measure := by
    simpa only [uniformProbability, Measure.restrict_apply_univ, Function.comp_def] using hmap
  rw [hmap']
  rw [← W.measure_normalize (open_domain_measure_ne_zero ho hn)]
  exact WeightedSobolev.compactProbabilityWeight_measure ho hb hn _ hpw hpp

include ho hb hn hV hbound hp hMp hT in
theorem uniform_radius_isProbability :
    IsProbabilityMeasure (uniformProbability p D (radius p T V)) :=
  uniformProbability_isProbability p ho hb hn (radius_continuousOn p T hV)
    (fun x hx => radius_pos hp hT (potential_upper_nonneg hn hbound) hMp (hbound x hx).2)

end HotSpots.Barrel
