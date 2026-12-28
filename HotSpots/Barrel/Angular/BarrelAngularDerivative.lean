import HotSpots.Barrel.Angular.BarrelSampleDerivative
import HotSpots.Sobolev.Approximation.LipschitzWeakGradient

/-! Differentiation under the actual angular probability integral. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.Barrel

def angularDifferential {k p : ℕ} (f : Space (k + p) → ℝ) (z : Space (k + p))
    (ω : Polar.UnitSphere p) : Space (k + p) →L[ℝ] ℝ :=
  (fderiv ℝ f (sphericalSample ω z)).comp (sampleDerivative z ω)

theorem angularDifferential_continuous {k p : ℕ} {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) (z : Space (k + p)) : Continuous (angularDifferential f z) :=
  ((hf.continuous_fderiv one_ne_zero).comp (sphericalSample_angle_continuous z)).clm_comp
    (sampleDerivative_angle_continuous z)

theorem angularIntegral_hasFDerivAt {k p : ℕ} (hp : 0 < p)
    {f : Space (k + p) → ℝ} {L : ℝ≥0} (hf : ContDiff ℝ 1 f)
    (hL : LipschitzWith L f) {z : Space (k + p)} (hz : fiberMap k p z ≠ 0) :
    Integrable (angularDifferential f z) (Polar.sphereProbability p) ∧
      HasFDerivAt (angularIntegral f)
        (∫ ω, angularDifferential f z ω ∂Polar.sphereProbability p) z := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  apply hasFDerivAt_integral_of_dominated_loc_of_lip
    (s := univ) (bound := fun _ => (L : ℝ)) (by simp)
  · exact Eventually.of_forall fun x =>
      (hf.continuous.comp (sphericalSample_angle_continuous x)).aestronglyMeasurable
  · exact angular_integrand_integrable hp hf.continuous z
  · exact (angularDifferential_continuous hf z).aestronglyMeasurable
  · exact Eventually.of_forall fun ω => by
      rw [Real.nnabs_coe]
      convert (hL.comp (sphericalSample_lipschitz (k := k) ω)).lipschitzOnWith (s := univ)
        using 1 <;> first | rfl | simp
  · exact integrable_const _
  · exact Eventually.of_forall fun ω =>
      ((hf.differentiable one_ne_zero _).hasFDerivAt).comp z (sphericalSample_hasFDerivAt hz ω)

theorem angularIntegral_hasH1Gradient {k p : ℕ} (hp : 0 < p)
    {f : Space (k + p) → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {O : Set (Space (k + p))} (ho : IsOpen O) (hb : Bornology.IsBounded O) :
    HasH1Gradient O (angularIntegral f) (gradient (angularIntegral f)) :=
  LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded ho hb
    (angularIntegral_lipschitz hp hf).lipschitzOnWith

end HotSpots.Barrel
