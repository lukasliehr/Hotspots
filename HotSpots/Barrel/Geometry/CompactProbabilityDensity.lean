import HotSpots.Wings.Confinement.CompactPositiveWeight
import HotSpots.Spectrum.Forms.ConstantMode
import HotSpots.Core.Interval.NormalizedDensityBound
import HotSpots.Core.SpectralGap.WeightRealIntegral

/-! Exact probability normalization of positive densities on a compact closure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hn : D.Nonempty) (f : Space d → ℝ) (hf : ContinuousOn f (closure D))
  (hp : ∀ x ∈ closure D, 0 < f x)

include hb in
theorem bounded_domain_finite : IsFiniteMeasure (volume.restrict D) := ⟨by
  simpa only [Measure.restrict_apply_univ] using hb.measure_lt_top (μ := volume)⟩

theorem compact_density_mass :
    (compactPositiveWeight ho.measurableSet hb.isCompact_closure hn f hf hp).measure.real univ =
      ∫ x in D, f x := by
  let W := compactPositiveWeight ho.measurableSet hb.isCompact_closure hn f hf hp
  have h := W.integral_real_density
    (compactPositiveWeight_density ho.measurableSet hb.isCompact_closure hn f hf hp) (fun _ => (1 : ℝ))
  simpa only [integral_const, smul_eq_mul, mul_one] using h

include ho hb hn hf hp in
theorem compact_density_mass_pos : 0 < ∫ x in D, f x := by
  let := bounded_domain_finite hb
  rw [← compact_density_mass ho hb hn f hf hp]
  exact BoundedWeight.mass_real_pos _ (open_domain_measure_ne_zero ho hn)

def compactProbabilityWeight : Weight D := by
  let := bounded_domain_finite hb
  exact (compactPositiveWeight ho.measurableSet hb.isCompact_closure hn f hf hp).normalize
    (open_domain_measure_ne_zero ho hn)

instance compactProbabilityWeight_isProbability :
    IsProbabilityMeasure (compactProbabilityWeight ho hb hn f hf hp).measure := by
  let := bounded_domain_finite hb
  unfold compactProbabilityWeight
  infer_instance

theorem compactProbabilityWeight_density :
    (fun x => ((compactProbabilityWeight ho hb hn f hf hp).density x : ℝ)) =ᵐ[volume.restrict D]
      (fun x => f x / ∫ y in D, f y) := by
  let := bounded_domain_finite hb
  filter_upwards [compactPositiveWeight_density ho.measurableSet hb.isCompact_closure hn f hf hp] with x hx
  rw [compactProbabilityWeight, BoundedWeight.normalize_density,
    compact_density_mass ho hb hn f hf hp, hx]
  exact (div_eq_inv_mul _ _).symm

theorem compactProbabilityWeight_measure :
    (compactProbabilityWeight ho hb hn f hf hp).measure =
      (volume.restrict D).withDensity (fun x => ENNReal.ofReal (f x / ∫ y in D, f y)) := by
  apply withDensity_congr_ae
  filter_upwards [compactProbabilityWeight_density ho hb hn f hf hp] with x hx
  simpa only [ENNReal.ofReal_coe_nnreal] using congrArg ENNReal.ofReal hx

include ho hb hn hf hp in
theorem compact_normalizedDensity_isProbability :
    IsProbabilityMeasure ((volume.restrict D).withDensity
      (fun x => ENNReal.ofReal (f x / ∫ y in D, f y))) := by
  rw [← compactProbabilityWeight_measure ho hb hn f hf hp]
  infer_instance

end HotSpots.WeightedSobolev
