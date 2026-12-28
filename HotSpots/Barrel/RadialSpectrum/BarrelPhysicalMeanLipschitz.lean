import HotSpots.Barrel.RadialSpectrum.BarrelPhysicalMean

/-! A uniform Lipschitz bound for the physical profile, in product
coordinates. It applies to the entire real-radius axis. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Barrel

theorem fixedSliceMap_norm_le {k p : ℕ} (θ : Polar.UnitSphere p) (q : Space k × ℝ) :
    ‖fixedSliceMap (θ : Space p) q‖ ≤ 2 * ‖q‖ := by
  have hθ : ‖(θ : Space p)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have he := coordinates_norm_square k p (fixedSliceMap (θ : Space p) q)
  rw [fixedSliceMap_apply, slicePoint_coordinates, norm_smul, hθ, mul_one] at he
  have hx : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
  have hr : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
  rw [fixedSliceMap_apply]
  nlinarith [norm_nonneg (slicePoint q.1 q.2 (θ : Space p)), norm_nonneg q,
    sq_nonneg ‖q‖, pow_le_pow_left₀ (norm_nonneg _) hx 2, pow_le_pow_left₀ (norm_nonneg _) hr 2]

theorem fixedSliceMap_lipschitz {k p : ℕ} (θ : Polar.UnitSphere p) :
    LipschitzWith 2 (fixedSliceMap (k := k) (θ : Space p)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact fixedSliceMap_norm_le θ (x - y)

theorem physicalMean_integrable {k p : ℕ} (hp : 0 < p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space (k + p) → E}
    (hf : Continuous f) (q : Space k × ℝ) :
    Integrable (fun θ : Polar.UnitSphere p => f (slicePoint q.1 q.2 (θ : Space p)))
      (Polar.sphereProbability p) := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  apply (hf.comp (show Continuous (fun θ : Polar.UnitSphere p => slicePoint q.1 q.2 (θ : Space p)) by
    unfold slicePoint; fun_prop)).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_compactSpace _

theorem physicalMean_lipschitz {k p : ℕ} (hp : 0 < p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Space (k + p) → E} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith (L * 2) (physicalMean f) := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, physicalMean, physicalMean,
    ← integral_sub (physicalMean_integrable hp hf.continuous x) (physicalMean_integrable hp hf.continuous y)]
  have h := norm_integral_le_of_norm_le_const (μ := Polar.sphereProbability p)
    (C := ((L * 2 : ℝ≥0) : ℝ) * dist x y)
    (Eventually.of_forall fun θ : Polar.UnitSphere p => by
      have h := (hf.comp (fixedSliceMap_lipschitz (k := k) θ)).dist_le_mul x y
      simpa only [fixedSliceMap_apply, dist_eq_norm] using h)
  simpa [fixedSliceMap_apply] using h

end HotSpots.Barrel
