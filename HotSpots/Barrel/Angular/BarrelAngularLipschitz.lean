import HotSpots.Barrel.Angular.BarrelAngularFormula

/-! Continuous angular averages have their natural values on the axis;
global Lipschitz bounds survive averaging without any loss. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped NNReal

namespace HotSpots.Barrel

theorem sphericalSample_angle_continuous {k p : ℕ} (z : Space (k + p)) :
    Continuous (fun ω : Polar.UnitSphere p => sphericalSample ω z) := by
  unfold sphericalSample
  fun_prop

theorem angular_integrand_integrable {k p : ℕ} (hp : 0 < p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space (k + p) → E}
    (hf : Continuous f) (z : Space (k + p)) :
    Integrable (fun ω : Polar.UnitSphere p => f (sphericalSample ω z)) (Polar.sphereProbability p) := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  exact (hf.comp (sphericalSample_angle_continuous z)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem angularIntegral_lipschitz {k p : ℕ} (hp : 0 < p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Space (k + p) → E} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (angularIntegral f) := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, angularIntegral, angularIntegral,
    ← integral_sub (angular_integrand_integrable hp hf.continuous x)
      (angular_integrand_integrable hp hf.continuous y)]
  have h := norm_integral_le_of_norm_le_const
    (μ := Polar.sphereProbability p) (C := (L : ℝ) * dist x y)
    (Eventually.of_forall fun ω : Polar.UnitSphere p => by
      have h := (hf.comp (sphericalSample_lipschitz (k := k) ω)).dist_le_mul x y
      simpa only [dist_eq_norm, mul_one] using h)
  simpa using h

theorem angularIntegral_axis {k p : ℕ} (hp : 0 < p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Space (k + p) → E)
    {z : Space (k + p)} (hz : fiberMap k p z = 0) : angularIntegral f z = f z := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  have he (ω : Polar.UnitSphere p) : sphericalSample ω z = z := by
    apply (coordinates k p).injective
    rw [sphericalSample_coordinates, hz, norm_zero, zero_smul]
    apply Prod.ext
    · rfl
    · exact hz.symm
  simp [angularIntegral, he]

end HotSpots.Barrel
