import HotSpots.Barrel.RadialSpectrum.BarrelPhysicalMeanDerivative
import HotSpots.Barrel.RadialSpectrum.FiberwiseScaling

/-! The ordinary chain rule at each differentiability point of the actual
radius gives the exact base and normalized-radius partial derivatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Barrel

def smoothProfileA {k p : ℕ} (f : Space (k + p) → ℝ) (R : Space k → ℝ)
    (q : Space k × ℝ) : Space k :=
  physicalBase f (q.1, R q.1 * q.2) +
    (q.2 * physicalRadial f (q.1, R q.1 * q.2)) • gradient R q.1

def smoothProfileB {k p : ℕ} (f : Space (k + p) → ℝ) (R : Space k → ℝ)
    (q : Space k × ℝ) : ℝ := R q.1 * physicalRadial f (q.1, R q.1 * q.2)

theorem fiberScale_hasFDerivAt {k : ℕ} {R : Space k → ℝ} {q : Space k × ℝ}
    (hR : DifferentiableAt ℝ R q.1) :
    HasFDerivAt (MeasureTransport.fiberScale R)
      ((ContinuousLinearMap.fst ℝ (Space k) ℝ).prod
        (q.2 • ((fderiv ℝ R q.1).comp (ContinuousLinearMap.fst ℝ (Space k) ℝ)) +
          R q.1 • ContinuousLinearMap.snd ℝ (Space k) ℝ)) q := by
  have hr := hR.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk (hr.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
  convert h using 1 <;> first | rfl | simp only [Function.comp_def, add_comm]

theorem smoothProfile_fderiv_apply {k p : ℕ} (hp : 0 < p) {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) {R : Space k → ℝ} {q : Space k × ℝ}
    (hR : DifferentiableAt ℝ R q.1) (v : Space k × ℝ) :
    fderiv ℝ (smoothProfile f R) q v = inner ℝ (smoothProfileA f R q) v.1 + smoothProfileB f R q * v.2 := by
  have hm := (physicalMean_contDiff_nat hp hf).differentiable one_ne_zero
  have h := (hm (MeasureTransport.fiberScale R q)).hasFDerivAt.comp q (fiberScale_hasFDerivAt hR)
  change HasFDerivAt (smoothProfile f R) _ q at h
  rw [h.fderiv, ContinuousLinearMap.comp_apply, physicalMean_fderiv_apply hp hf]
  have he₁ : (ContinuousLinearMap.fst ℝ (Space k) ℝ) v = v.1 := rfl
  have he₂ : (ContinuousLinearMap.snd ℝ (Space k) ℝ) v = v.2 := rfl
  simp only [ContinuousLinearMap.prod_apply, he₁, he₂,
    add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    smoothProfileA, smoothProfileB, MeasureTransport.fiberScale, inner_add_left, real_inner_smul_left,
    inner_gradient_left]
  ring

theorem smoothProfile_hasFDerivAt {k p : ℕ} (hp : 0 < p) {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) {R : Space k → ℝ} {q : Space k × ℝ}
    (hR : DifferentiableAt ℝ R q.1) :
    HasFDerivAt (smoothProfile f R)
      (((innerSL ℝ (smoothProfileA f R q)).comp (ContinuousLinearMap.fst ℝ (Space k) ℝ)) +
        (smoothProfileB f R q) • ContinuousLinearMap.snd ℝ (Space k) ℝ) q := by
  have hm := (physicalMean_contDiff_nat hp hf).differentiable one_ne_zero
  have hd : DifferentiableAt ℝ (smoothProfile f R) q :=
    (hm _).comp q (fiberScale_hasFDerivAt hR).differentiableAt
  convert hd.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro v
  exact (smoothProfile_fderiv_apply hp hf hR v).symm

theorem smoothProfile_hasDerivAt_s {k p : ℕ} (hp : 0 < p) {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) (R : Space k → ℝ) (x : Space k) (s : ℝ) :
    HasDerivAt (fun t => smoothProfile f R (x, t)) (smoothProfileB f R (x, s)) s := by
  have hm := physicalMean_hasFDerivAt hp hf (x, R x * s)
  have h := hm.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk ((hasDerivAt_id s).const_mul (R x)))
  have he : (∫ θ : Polar.UnitSphere p, physicalDifferential f (x, R x * s) (θ : Space p)
      ∂Polar.sphereProbability p) (0, R x) = smoothProfileB f R (x, s) := by
    rw [← hm.fderiv, physicalMean_fderiv_apply hp hf]
    simp only [inner_zero_right, zero_add, smoothProfileB]
    ring
  simp only [mul_one, he] at h
  convert h using 1 <;> rfl

theorem smoothProfile_energy_components {k p : ℕ} (f : Space (k + p) → ℝ)
    {R : Space k → ℝ} {q : Space k × ℝ} (hR : R q.1 ≠ 0) :
    smoothProfileA f R q - (q.2 / R q.1 * smoothProfileB f R q) • gradient R q.1 =
      physicalBase f (q.1, R q.1 * q.2) ∧
    smoothProfileB f R q / R q.1 = physicalRadial f (q.1, R q.1 * q.2) := by
  have he : q.2 / R q.1 * smoothProfileB f R q = q.2 * physicalRadial f (q.1, R q.1 * q.2) := by
    unfold smoothProfileB
    field_simp
  constructor
  · rw [he, smoothProfileA, add_sub_cancel_right]
  · simp only [smoothProfileB, mul_div_cancel_left₀ _ hR]

end HotSpots.Barrel
