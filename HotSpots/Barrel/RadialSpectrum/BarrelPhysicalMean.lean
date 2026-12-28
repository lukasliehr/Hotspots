import HotSpots.Barrel.RadialSpectrum.CompactSmoothParameterIntegral
import HotSpots.Barrel.Angular.BarrelSphereSlice

/-! The physical profile is defined by integration over the whole sphere.
It is smooth at every real radius, including zero, for a smooth ambient
function. No arbitrary L2 representative is evaluated along a ray. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff ENNReal

namespace HotSpots.Barrel

def physicalMean {k p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space (k + p) → E) (q : Space k × ℝ) : E :=
  ∫ θ : Polar.UnitSphere p, f (slicePoint q.1 q.2 (θ : Space p)) ∂Polar.sphereProbability p

def smoothProfile {k p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space (k + p) → E) (R : Space k → ℝ) (q : Space k × ℝ) : E :=
  physicalMean f (q.1, R q.1 * q.2)

theorem physicalMean_angularAssembly {k p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space (k + p) → E) (q : Space k × Polar.PositiveRadius) (θ : Polar.UnitSphere p) :
    physicalMean f (q.1, q.2.1) = angularIntegral f (angularAssembly k p (q, θ)) := by
  rw [angularIntegral_assembly]
  simp only [physicalMean, ProductAverage.average, slicePoint_assembly]

theorem physicalMean_contDiff_nat {k p n : ℕ} (hp : 0 < p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Space (k + p) → E} (hf : ContDiff ℝ n f) : ContDiff ℝ n (physicalMean f) := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  apply CompactParameter.contDiff_integral_nat (Polar.sphereProbability p) n
    (F := fun z : (Space k × ℝ) × Space p => f (slicePoint z.1.1 z.1.2 z.2))
  · unfold slicePoint
    fun_prop
  · exact continuous_subtype_val

theorem physicalMean_contDiff {k p : ℕ} (hp : 0 < p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Space (k + p) → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (physicalMean f) := by
  apply contDiff_infty.mpr
  intro n
  exact physicalMean_contDiff_nat hp (contDiff_infty.mp hf n)

theorem smoothProfile_contDiff_s {k p : ℕ} (hp : 0 < p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Space (k + p) → E} (hf : ContDiff ℝ ∞ f) (R : Space k → ℝ) (x : Space k) :
    ContDiff ℝ ∞ (fun s : ℝ => smoothProfile f R (x, s)) := by
  change ContDiff ℝ ∞ (fun s : ℝ => physicalMean f (x, R x * s))
  exact (physicalMean_contDiff hp hf).comp (by fun_prop)

def fixedSliceMap {k p : ℕ} (θ : Space p) : Space k × ℝ →L[ℝ] Space (k + p) :=
  (coordinates k p).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ (Space k) ℝ).prod
      ((ContinuousLinearMap.snd ℝ (Space k) ℝ).smulRight θ))

theorem fixedSliceMap_apply {k p : ℕ} (θ : Space p) (q : Space k × ℝ) :
    fixedSliceMap θ q = slicePoint q.1 q.2 θ := by
  apply (coordinates k p).injective
  rw [slicePoint_coordinates]
  exact (coordinates k p).apply_symm_apply _

def physicalDifferential {k p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space (k + p) → E) (q : Space k × ℝ) (θ : Space p) : Space k × ℝ →L[ℝ] E :=
  (fderiv ℝ f (slicePoint q.1 q.2 θ)).comp (fixedSliceMap θ)

theorem physicalMean_hasFDerivAt {k p : ℕ} (hp : 0 < p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Space (k + p) → E} (hf : ContDiff ℝ 1 f) (q : Space k × ℝ) :
    HasFDerivAt (physicalMean f)
      (∫ θ : Polar.UnitSphere p, physicalDifferential f q (θ : Space p) ∂Polar.sphereProbability p) q := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  let F : (Space k × ℝ) × Space p → E := fun z => f (slicePoint z.1.1 z.1.2 z.2)
  have hF : ContDiff ℝ 1 F := by unfold F slicePoint; fun_prop
  have he (θ : Space p) : CompactParameter.baseDerivative F (q, θ) = physicalDifferential f q θ := by
    apply (CompactParameter.baseDerivative_hasFDerivAt (hF.differentiable one_ne_zero) q θ).unique
    have h := ((hf.differentiable one_ne_zero) (fixedSliceMap θ q)).hasFDerivAt.comp q
      (fixedSliceMap θ).hasFDerivAt
    simp only [fixedSliceMap_apply, Function.comp_def] at h
    convert h using 1 <;> rfl
  have h := CompactParameter.hasFDerivAt_integral (Polar.sphereProbability p) hF
    (i := fun θ : Polar.UnitSphere p => (θ : Space p)) continuous_subtype_val q
  simp only [he] at h
  convert h using 1 <;> rfl

end HotSpots.Barrel
