import HotSpots.Barrel.Angular.BarrelAngularL2
import HotSpots.Barrel.Angular.BarrelSphericalSample

/-! The transported projection is the actual spherical integral, interpreted
almost everywhere. The representative formula is established by Fubini. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

def angularIntegral {k p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space (k + p) → E) (z : Space (k + p)) : E :=
  ∫ ω : Polar.UnitSphere p, f (sphericalSample ω z) ∂Polar.sphereProbability p

theorem angularIntegral_assembly {k p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space (k + p) → E) (z : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :
    angularIntegral f (angularAssembly k p z) =
      ProductAverage.average (Polar.sphereProbability p) (fun q => f (angularAssembly k p q)) z.1 := by
  simp only [angularIntegral, sphericalSample_assembly, ProductAverage.average]

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) {w : Space k → ℝ≥0∞} (hw : Measurable w)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem angularProjection_ae (F : Lp E 2 (weightedVolume p D R w)) :
    angularProjection hp ho hR hw F =ᵐ[weightedVolume p D R w] angularIntegral F := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  have h₁ := polarEquiv_ae hp ho hR hw (angularProjection hp ho hR hw F)
  rw [angularProjection_polar] at h₁
  have h₂ := ProductAverage.projection_ae (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    (polarEquiv hp ho hR hw F)
  have h₃ := ProductAverage.average_congr (weightedPhysicalMeasure p D R w) (Polar.sphereProbability p)
    (polarEquiv_ae hp ho hR hw F)
  have h₄ := (measurePreserving_fst (μ := weightedPhysicalMeasure p D R w)
    (ν := Polar.sphereProbability p)).quasiMeasurePreserving.ae_eq h₃
  have h := h₁.symm.trans (h₂.trans h₄)
  apply (congrArg (fun μ : Measure (Space (k + p)) =>
    (fun z => angularProjection hp ho hR hw F z) =ᵐ[μ] angularIntegral F)
      (weighted_angularAssembly_preserving hp ho hR hw).map_eq).mp
  apply (angularAssembly_measurableEmbedding k p).ae_map_iff.mpr
  filter_upwards [h] with z hz
  rw [angularIntegral_assembly]
  exact hz

end HotSpots.Barrel
