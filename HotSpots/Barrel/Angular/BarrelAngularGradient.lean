import HotSpots.Barrel.Angular.BarrelAngularDerivative

/-! Base and radial components of the actual angular average gradient. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Barrel

def angularBase {k p : ℕ} (f : Space (k + p) → ℝ) (z : Space (k + p)) : Space k :=
  ∫ ω, baseMap k p (gradient f (sphericalSample ω z)) ∂Polar.sphereProbability p

def angularRadial {k p : ℕ} (f : Space (k + p) → ℝ) (z : Space (k + p)) : ℝ :=
  ∫ ω : Polar.UnitSphere p, inner ℝ (fiberMap k p (gradient f (sphericalSample ω z)))
    (ω : Space p) ∂Polar.sphereProbability p

def angularGradient {k p : ℕ} (f : Space (k + p) → ℝ) (z : Space (k + p)) : Space (k + p) :=
  (coordinates k p).symm (angularBase f z, angularRadial f z • radialDirection (fiberMap k p z))

theorem angular_components_integrable {k p : ℕ} (hp : 0 < p)
    {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f) (z : Space (k + p)) :
    Integrable (fun ω : Polar.UnitSphere p => baseMap k p (gradient f (sphericalSample ω z)))
      (Polar.sphereProbability p) ∧
    Integrable (fun ω : Polar.UnitSphere p => inner ℝ
      (fiberMap k p (gradient f (sphericalSample ω z))) (ω : Space p)) (Polar.sphereProbability p) := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  have hc := (continuous_gradient hf).comp (sphericalSample_angle_continuous z)
  constructor
  · exact ((baseMap k p).continuous.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (((fiberMap k p).continuous.comp hc).inner continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem angularDifferential_apply {k p : ℕ} (f : Space (k + p) → ℝ)
    (z v : Space (k + p)) (ω : Polar.UnitSphere p) :
    angularDifferential f z ω v =
      inner ℝ (baseMap k p (gradient f (sphericalSample ω z))) (baseMap k p v) +
      inner ℝ (fiberMap k p (gradient f (sphericalSample ω z))) (ω : Space p) *
        inner ℝ (radialDirection (fiberMap k p z)) (fiberMap k p v) := by
  change fderiv ℝ f (sphericalSample ω z) (sampleDerivative z ω v) = _
  rw [← inner_gradient_left, coordinates_inner, sampleDerivative_coordinates]
  simp only [← baseMap_apply, ← fiberMap_apply, real_inner_smul_right]
  ring

theorem angularGradient_inner {k p : ℕ} (hp : 0 < p)
    {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f) (z v : Space (k + p)) :
    inner ℝ (angularGradient f z) v =
      ∫ ω, angularDifferential f z ω v ∂Polar.sphereProbability p := by
  obtain ⟨hb, hr⟩ := angular_components_integrable hp hf z
  have hbi : Integrable (fun ω : Polar.UnitSphere p =>
      inner ℝ (baseMap k p (gradient f (sphericalSample ω z))) (baseMap k p v))
      (Polar.sphereProbability p) := by
    exact hb.inner_const (baseMap k p v)
  rw [coordinates_inner, angularGradient, (coordinates k p).apply_symm_apply]
  simp only [← baseMap_apply, ← fiberMap_apply, real_inner_smul_left, angularBase, angularRadial]
  rw [real_inner_comm, ← integral_inner hb,
    ← integral_mul_const, ← integral_add (Integrable.const_inner (baseMap k p v) hb)
      (hr.mul_const _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    dsimp only
    rw [angularDifferential_apply, real_inner_comm (baseMap k p v)]

theorem angularIntegral_gradient {k p : ℕ} (hp : 0 < p)
    {f : Space (k + p) → ℝ} {L : ℝ≥0} (hf : ContDiff ℝ 1 f)
    (hL : LipschitzWith L f) {z : Space (k + p)} (hz : fiberMap k p z ≠ 0) :
    gradient (angularIntegral f) z = angularGradient f z := by
  obtain ⟨hi, hd⟩ := angularIntegral_hasFDerivAt hp hf hL hz
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.integral_apply hi v,
    angularGradient_inner hp hf]

end HotSpots.Barrel
