import HotSpots.Sobolev.Cylinder.CylinderHalfWeights

/-! The factor of two from reflection cancels exactly under the actual
probability normalizations of the full and half weighted measures. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A)
  (W : WeightedSobolev.Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
  [IsFiniteMeasure (volume.restrict (slab (-A) A B))]
  [IsFiniteMeasure (volume.restrict (domain A B))]
  (hfull : volume.restrict (slab (-A) A B) ≠ 0)
  (hhalf : volume.restrict (domain A B) ≠ 0)

omit [IsFiniteMeasure (volume.restrict (domain A B))] in
include hsym in
theorem normalizedWeight_symmetry :
    (fun z => (W.normalize hfull).density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)]
      (W.normalize hfull).density := by
  filter_upwards [hsym] with z hz
  change (W.measure univ).toNNReal⁻¹ * W.density (reflection n z) =
    (W.measure univ).toNNReal⁻¹ * W.density z
  rw [hz]

include hsym in
theorem normalized_even_integral {f : Space (n + 1) → ℝ} (ho : IsOpen B)
    (hi : Integrable f W.measure)
    (he : (fun z => f (reflection n z)) =ᵐ[W.measure] f) :
    (∫ z, f z ∂(W.normalize hfull).measure) =
      ∫ z, f z ∂((positiveWeight hA W).normalize hhalf).measure := by
  rw [W.measure_normalize hfull, (positiveWeight hA W).measure_normalize hhalf,
    integral_smul_measure, integral_smul_measure,
    weighted_even_integral hA W hsym ho hi he, weighted_full_mass hA W hsym]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    smul_eq_mul, mul_inv_rev]
  ring

include hsym in
theorem normalized_integral_of_half_representatives {F f : Space (n + 1) → ℝ} (ho : IsOpen B)
    (hi : Integrable F W.measure)
    (hl : F =ᵐ[volume.restrict (slab (-A) 0 B)] (fun z => f (reflection n z)))
    (hr : F =ᵐ[volume.restrict (domain A B)] f) :
    (∫ z, F z ∂(W.normalize hfull).measure) =
      ∫ z, f z ∂((positiveWeight hA W).normalize hhalf).measure := by
  rw [W.measure_normalize hfull, (positiveWeight hA W).measure_normalize hhalf,
    integral_smul_measure, integral_smul_measure,
    weighted_integral_of_half_representatives hA W hsym ho hi hl hr, weighted_full_mass hA W hsym]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    smul_eq_mul, mul_inv_rev]
  ring

end HotSpots.Cylinder
