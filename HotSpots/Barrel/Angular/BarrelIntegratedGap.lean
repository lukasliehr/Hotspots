import HotSpots.Barrel.Angular.BarrelSliceGap

/-! Integrate the sharp slice gap over the actual moving-radius measure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

def polarScalarRemainder {k p : ℕ} (f : Space (k + p) → ℝ)
    (q : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) : ℝ :=
  f (angularAssembly k p q) - angularIntegral f (angularAssembly k p q)

def polarVectorRemainder {k p : ℕ} (g : Space (k + p) → Space (k + p))
    (q : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) : Space (k + p) :=
  g (angularAssembly k p q) - polarGradientAverage g q

theorem polar_remainder_slice_gap {k p : ℕ} (hp : 2 ≤ p) {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) (q : Space k × Polar.PositiveRadius) :
    ((p : ℝ) - 1) * (∫ θ, (polarScalarRemainder f (q, θ)) ^ 2 ∂Polar.sphereProbability p) ≤
      q.2.1 ^ 2 * ∫ θ, ‖polarVectorRemainder (gradient f) (q, θ)‖ ^ 2 ∂Polar.sphereProbability p := by
  have h := fiberSlice_gap hp hf q.1 q.2.1
    (∫ θ, baseMap k p (gradient f (angularAssembly k p (q, θ))) ∂Polar.sphereProbability p)
    (∫ θ : Polar.UnitSphere p, inner ℝ (θ : Space p)
      (fiberMap k p (gradient f (angularAssembly k p (q, θ)))) ∂Polar.sphereProbability p)
  simpa only [fiberSlice, slicePoint_assembly, polarScalarRemainder, polarVectorRemainder,
    polarGradientAverage, angularIntegral_assembly, ProductAverage.average] using h

theorem weightedPhysical_ae_region {k p : ℕ} {D : Set (Space k)} (ho : IsOpen D)
    {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (w : Space k → ℝ≥0∞) :
    ∀ᵐ q ∂weightedPhysicalMeasure p D R w, q ∈ physicalRegion D R := by
  unfold weightedPhysicalMeasure physicalDensity
  rw [withDensity_indicator (physicalRegion_isOpen ho hR).measurableSet]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (physicalRegion_isOpen ho hR).measurableSet)

theorem integrated_angular_gap {k p : ℕ} (hp : 2 ≤ p) {D : Set (Space k)} (ho : IsOpen D)
    {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (w : Space k → ℝ≥0∞)
    {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f) {Rstar : ℝ}
    (hbound : ∀ x ∈ D, R x ≤ Rstar)
    (hs : Integrable (fun q => (polarScalarRemainder f q) ^ 2)
      ((weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)))
    (hg : Integrable (fun q => ‖polarVectorRemainder (gradient f) q‖ ^ 2)
      ((weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p))) :
    ((p : ℝ) - 1) * (∫ q, (polarScalarRemainder f q) ^ 2
      ∂(weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)) ≤
      Rstar ^ 2 * ∫ q, ‖polarVectorRemainder (gradient f) q‖ ^ 2
        ∂(weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p) := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability (by omega)
  rw [integral_prod _ hs, integral_prod _ hg, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hs.integral_prod_left.const_mul _) (hg.integral_prod_left.const_mul _)
  filter_upwards [weightedPhysical_ae_region (p := p) ho hR w] with q hq
  have hr : q.2.1 ≤ Rstar := hq.2.le.trans (hbound q.1 hq.1)
  have hsq : q.2.1 ^ 2 ≤ Rstar ^ 2 := pow_le_pow_left₀ q.2.2.out.le hr 2
  exact (polar_remainder_slice_gap hp hf q).trans
    (mul_le_mul_of_nonneg_right hsq (integral_nonneg fun _ => sq_nonneg _))

end HotSpots.Barrel
