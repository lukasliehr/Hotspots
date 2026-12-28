import HotSpots.Wings.Confinement.WingMass
import HotSpots.Core.SpectralGap.WeightRealIntegral
import HotSpots.Core.SpectralGap.NormalizedIntegrals

/-! The actual normalized wing probability and its full and restricted integral formulas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Wing

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

def probabilityWeight (ell : ℝ) : WeightedSobolev.Weight (domain n m) :=
  (weight hc hm hM hn hE ell).normalize
    (open_domain_measure_ne_zero (domain_open n m) (domain_nonempty hn hm))

def probability (ell : ℝ) : Measure (Space (n + 1)) := (probabilityWeight hc hm hM hn hE ell).measure

instance probability_isProbability (ell : ℝ) : IsProbabilityMeasure (probability hc hm hM hn hE ell) :=
  BoundedWeight.probabilityMeasure_normalize _ _

theorem probability_integral (ell : ℝ) (f : Space (n + 1) → ℝ) :
    (∫ z, f z ∂probability hc hm hM hn hE ell) =
      (∫ z in domain n m, density E c m ell z * f z) / normalization E c m ell := by
  change (∫ z, f z ∂((weight hc hm hM hn hE ell).normalize _).measure) = _
  rw [BoundedWeight.integral_normalize, weight_mass,
    (weight hc hm hM hn hE ell).integral_real_density (weight_density hc hm hM hn hE ell)]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem probability_setIntegral (ell : ℝ) {U : Set (Space (n + 1))}
    (hU : MeasurableSet U) (hUD : U ⊆ domain n m) (f : Space (n + 1) → ℝ) :
    (∫ z in U, f z ∂probability hc hm hM hn hE ell) =
      (∫ z in U, density E c m ell z * f z) / normalization E c m ell := by
  rw [← integral_indicator hU, probability_integral]
  have heq : (fun z => density E c m ell z * U.indicator f z) =
      U.indicator (fun z => density E c m ell z * f z) := by
    funext z
    by_cases hz : z ∈ U <;> simp [hz]
  rw [heq, integral_indicator hU, Measure.restrict_restrict hU, inter_eq_left.mpr hUD]

end HotSpots.Wing
