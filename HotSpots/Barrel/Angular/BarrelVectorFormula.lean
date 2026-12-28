import HotSpots.Barrel.Angular.BarrelVectorProjection

/-! Identification of the vector projection with the actual differential
of spherical averaging on smooth Lipschitz functions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

def polarGradientAverage {k p : ℕ} (g : Space (k + p) → Space (k + p))
    (q : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) : Space (k + p) :=
  (coordinates k p).symm
    (∫ θ, baseMap k p (g (angularAssembly k p (q.1, θ))) ∂Polar.sphereProbability p,
      (∫ θ : Polar.UnitSphere p, inner ℝ (θ : Space p)
        (fiberMap k p (g (angularAssembly k p (q.1, θ)))) ∂Polar.sphereProbability p) • (q.2 : Space p))

theorem polarGradientAverage_gradient {k p : ℕ} (f : Space (k + p) → ℝ)
    (q : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :
    polarGradientAverage (gradient f) q = angularGradient f (angularAssembly k p q) := by
  simp only [polarGradientAverage, angularGradient, angularBase, angularRadial,
    radialDirection_assembly, sphericalSample_assembly, real_inner_comm]

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) {w : Space k → ℝ≥0∞} (hw : Measurable w)

local instance vector_formula_probability : IsProbabilityMeasure (Polar.sphereProbability p) :=
  Polar.sphereProbability_isProbability (NeZero.pos p)

theorem angularVectorProjection_polar_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    {g : Space (k + p) → Space (k + p)} (hG : G =ᵐ[weightedVolume p D R w] g) :
    (fun q => angularVectorProjection hp ho hR hw G (angularAssembly k p q)) =ᵐ[
      (weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)] polarGradientAverage g := by
  let μ := weightedPhysicalMeasure p D R w
  let ν := Polar.sphereProbability p
  let Q := polarEquiv hp ho hR hw (E := Space (k + p))
  have hg : Q G =ᵐ[μ.prod ν] (fun q => g (angularAssembly k p q)) :=
    (polarEquiv_ae hp ho hR hw G).trans
      ((weighted_angularAssembly_preserving hp ho hR hw).quasiMeasurePreserving.ae_eq hG)
  have hb := ProductAverage.average_congr μ ν (hg.fun_comp (baseMap k p))
  have hr := ProductAverage.average_congr μ ν (hg.mono fun q hq =>
    congrArg (fun v => inner ℝ (polarDirection k p q) (fiberMap k p v)) hq)
  have hb' := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq hb
  have hr' := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq hr
  have hout := (polarEquiv_ae hp ho hR hw (angularVectorProjection hp ho hR hw G)).symm
  rw [angularVectorProjection_polar] at hout
  apply hout.trans
  have hpj := ProductGradient.projection_ae μ ν (polarDirection k p)
    (polarDirection_continuous k p).aestronglyMeasurable
    (Eventually.of_forall (polarDirection_norm k p)) (Q G)
  apply hpj.trans
  filter_upwards [hb', hr'] with q hbq hrq
  dsimp only [Function.comp_def] at hbq hrq
  rw [hbq, hrq]
  rfl

theorem angularVectorProjection_gradient_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    {f : Space (k + p) → ℝ} {L : ℝ≥0} (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f)
    (hG : G =ᵐ[weightedVolume p D R w] gradient f) :
    angularVectorProjection hp ho hR hw G =ᵐ[weightedVolume p D R w] gradient (angularIntegral f) := by
  have hpj := angularVectorProjection_polar_ae hp ho hR hw G hG
  apply (congrArg (fun μ : Measure (Space (k + p)) =>
    (fun z => angularVectorProjection hp ho hR hw G z) =ᵐ[μ] gradient (angularIntegral f))
      (weighted_angularAssembly_preserving hp ho hR hw).map_eq).mp
  apply (angularAssembly_measurableEmbedding k p).ae_map_iff.mpr
  filter_upwards [hpj] with q hq
  rw [hq, polarGradientAverage_gradient,
    angularIntegral_gradient hp hf hL (angularAssembly_fiber_ne_zero q)]

end HotSpots.Barrel
