import HotSpots.Barrel.RadialSpectrum.BarrelProfileTransport
import HotSpots.Barrel.Angular.BarrelWeightNormalization
import HotSpots.Barrel.Geometry.CompactProbabilityDensity

/-! Both probability laws have their actual positive finite normalizations.
The base density is exactly W(x) R(x)^p divided by its integral. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel.BaseWeight

variable {k : ℕ} {D : Set (Space k)} (W : BaseWeight D) (p : ℕ)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  {rmin rmax : ℝ} (hrmin : 0 < rmin) (hbound : ∀ x ∈ D, rmin ≤ R x ∧ R x ≤ rmax)

def profileDensity (x : Space k) : ℝ := (W.density x : ℝ) * R x ^ p

include ho hR in
theorem profileDensity_measurable : AEMeasurable (W.profileDensity p (R := R)) (volume.restrict D) :=
  W.measurable.coe_nnreal_real.aemeasurable.mul
    (((hR.mono subset_closure).aestronglyMeasurable ho.measurableSet).aemeasurable.pow_const p)

include hrmin hbound in
theorem profileDensity_bounds {x : Space k} (hx : x ∈ D) :
    (W.lower : ℝ) * rmin ^ p ≤ W.profileDensity p (R := R) x ∧
      W.profileDensity p (R := R) x ≤ (W.upper : ℝ) * rmax ^ p := by
  have hl : (W.lower : ℝ) ≤ W.density x := by exact_mod_cast W.lower_bound x hx
  have hu : (W.density x : ℝ) ≤ W.upper := by exact_mod_cast W.upper_bound x hx
  have hxpos := hrmin.le.trans (hbound x hx).1
  constructor
  · exact mul_le_mul hl (pow_le_pow_left₀ hrmin.le (hbound x hx).1 p)
      (pow_nonneg hrmin.le p) (NNReal.coe_nonneg _)
  · exact mul_le_mul hu (pow_le_pow_left₀ hxpos (hbound x hx).2 p)
      (pow_nonneg hxpos p) (NNReal.coe_nonneg _)

def profileWeight : WeightedSobolev.Weight D :=
  BoundedWeight.ofReal (W.profileDensity p (R := R)) (W.profileDensity_measurable p ho hR)
    (mul_pos (show (0 : ℝ) < W.lower from W.lower_pos) (pow_pos hrmin p))
    ((ae_restrict_mem ho.measurableSet).mono fun _ hx => (W.profileDensity_bounds p hrmin hbound hx).1)
    ((ae_restrict_mem ho.measurableSet).mono fun _ hx => (W.profileDensity_bounds p hrmin hbound hx).2)

theorem profileWeight_measure : (W.profileWeight p ho hR hrmin hbound).measure =
    profileBaseMeasure p D R W.ennDensity := by
  unfold profileWeight BoundedWeight.ofReal BoundedWeight.measure profileBaseMeasure
  congr 1
  funext x
  change ENNReal.ofReal ((W.density x : ℝ) * R x ^ p) =
    (W.density x : ℝ≥0∞) * ENNReal.ofReal (R x ^ p)
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

theorem profileWeight_density :
    (fun x => ((W.profileWeight p ho hR hrmin hbound).density x : ℝ)) =ᵐ[volume.restrict D]
      W.profileDensity p (R := R) := BoundedWeight.ofReal_density _ _ _ _ _

theorem profileWeight_mass : (W.profileWeight p ho hR hrmin hbound).measure.real univ =
    ∫ x in D, W.profileDensity p (R := R) x := by
  have h := (W.profileWeight p ho hR hrmin hbound).integral_real_density
    (W.profileWeight_density p ho hR hrmin hbound) (fun _ => (1 : ℝ))
  simpa only [integral_const, smul_eq_mul, mul_one] using h

variable (hb : Bornology.IsBounded D) (hn : D.Nonempty)

def profileProbabilityWeight : WeightedSobolev.Weight D := by
  let := WeightedSobolev.bounded_domain_finite hb
  exact (W.profileWeight p ho hR hrmin hbound).normalize
    (open_domain_measure_ne_zero ho hn)

theorem profileProbabilityWeight_measure :
    (W.profileProbabilityWeight p ho hR hrmin hbound hb hn).measure =
      profileBaseProbability p D R W.ennDensity := by
  let := WeightedSobolev.bounded_domain_finite hb
  rw [profileProbabilityWeight, BoundedWeight.measure_normalize,
    W.profileWeight_measure, profileBaseProbability]

include ho hR hrmin hbound hb hn in
theorem profileBaseProbability_isProbability :
    IsProbabilityMeasure (profileBaseProbability p D R W.ennDensity) := by
  let := WeightedSobolev.bounded_domain_finite hb
  rw [← W.profileProbabilityWeight_measure p ho hR hrmin hbound hb hn, profileProbabilityWeight]
  infer_instance

include ho hR hrmin hbound hb hn in
theorem profile_mass_pos : 0 < ∫ x in D, W.profileDensity p (R := R) x := by
  let := WeightedSobolev.bounded_domain_finite hb
  rw [← W.profileWeight_mass p ho hR hrmin hbound]
  exact BoundedWeight.mass_real_pos _ (open_domain_measure_ne_zero ho hn)

theorem profileProbabilityWeight_density :
    (fun x => ((W.profileProbabilityWeight p ho hR hrmin hbound hb hn).density x : ℝ)) =ᵐ[volume.restrict D]
      (fun x => W.profileDensity p (R := R) x / ∫ y in D, W.profileDensity p (R := R) y) := by
  let := WeightedSobolev.bounded_domain_finite hb
  filter_upwards [W.profileWeight_density p ho hR hrmin hbound] with x hx
  rw [profileProbabilityWeight, BoundedWeight.normalize_density, W.profileWeight_mass, hx]
  exact (div_eq_inv_mul _ _).symm

include ho hR hrmin hbound hb hn in
theorem profileBaseProbability_density : profileBaseProbability p D R W.ennDensity =
    (volume.restrict D).withDensity
      (fun x => ENNReal.ofReal (W.profileDensity p (R := R) x / ∫ y in D, W.profileDensity p (R := R) y)) := by
  rw [← W.profileProbabilityWeight_measure p ho hR hrmin hbound hb hn]
  apply withDensity_congr_ae
  filter_upwards [W.profileProbabilityWeight_density p ho hR hrmin hbound hb hn] with x hx
  simpa only [ENNReal.ofReal_coe_nnreal] using congrArg ENNReal.ofReal hx

end HotSpots.Barrel.BaseWeight
