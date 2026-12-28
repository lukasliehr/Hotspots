import HotSpots.Barrel.RadialSpectrum.BarrelPhysicalMean

/-! Exact base and physical-radius derivatives of the sphere-integral
profile. This formula also applies at zero radius. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Barrel

def physicalBase {k p : ℕ} (f : Space (k + p) → ℝ) (q : Space k × ℝ) : Space k :=
  ∫ θ : Polar.UnitSphere p, baseMap k p (gradient f (slicePoint q.1 q.2 (θ : Space p))) ∂Polar.sphereProbability p

def physicalRadial {k p : ℕ} (f : Space (k + p) → ℝ) (q : Space k × ℝ) : ℝ :=
  ∫ θ : Polar.UnitSphere p, inner ℝ (fiberMap k p (gradient f (slicePoint q.1 q.2 (θ : Space p))))
    (θ : Space p) ∂Polar.sphereProbability p

theorem fixedSliceMap_continuous {k p : ℕ} : Continuous (fixedSliceMap (k := k) (p := p)) := by
  have hc : Continuous (fun θ : Space p =>
      (ContinuousLinearMap.fst ℝ (Space k) ℝ, (ContinuousLinearMap.snd ℝ (Space k) ℝ).smulRight θ)) := by fun_prop
  exact continuous_const.clm_comp
    ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space k × ℝ)
      (F := Space k) (G := Space p) ℝ).continuous.comp hc)

theorem physicalDifferential_continuous {k p : ℕ} {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) (q : Space k × ℝ) : Continuous (physicalDifferential f q) := by
  apply ((hf.continuous_fderiv one_ne_zero).comp (show Continuous (slicePoint q.1 q.2) by
    unfold slicePoint; fun_prop)).clm_comp fixedSliceMap_continuous

theorem physical_components_integrable {k p : ℕ} (hp : 0 < p) {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) (q : Space k × ℝ) :
    Integrable (fun θ : Polar.UnitSphere p => baseMap k p (gradient f (slicePoint q.1 q.2 (θ : Space p))))
      (Polar.sphereProbability p) ∧
    Integrable (fun θ : Polar.UnitSphere p => inner ℝ
      (fiberMap k p (gradient f (slicePoint q.1 q.2 (θ : Space p)))) (θ : Space p))
      (Polar.sphereProbability p) := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  have hc : Continuous (fun θ : Polar.UnitSphere p => gradient f (slicePoint q.1 q.2 (θ : Space p))) := by
    apply (continuous_gradient hf).comp
    unfold slicePoint
    fun_prop
  constructor
  · exact ((baseMap k p).continuous.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (((fiberMap k p).continuous.comp hc).inner continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem physicalDifferential_apply {k p : ℕ} (f : Space (k + p) → ℝ)
    (q v : Space k × ℝ) (θ : Space p) :
    physicalDifferential f q θ v =
      inner ℝ (baseMap k p (gradient f (slicePoint q.1 q.2 θ))) v.1 +
      inner ℝ (fiberMap k p (gradient f (slicePoint q.1 q.2 θ))) θ * v.2 := by
  change fderiv ℝ f (slicePoint q.1 q.2 θ) (fixedSliceMap θ v) = _
  rw [fixedSliceMap_apply, ← inner_gradient_left, coordinates_inner, slicePoint_coordinates]
  simp only [← baseMap_apply, ← fiberMap_apply, real_inner_smul_right]
  ring

theorem physicalMean_fderiv_apply {k p : ℕ} (hp : 0 < p) {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) (q v : Space k × ℝ) :
    fderiv ℝ (physicalMean f) q v = inner ℝ (physicalBase f q) v.1 + physicalRadial f q * v.2 := by
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp
  have hd : Integrable (fun θ : Polar.UnitSphere p => physicalDifferential f q (θ : Space p))
      (Polar.sphereProbability p) :=
    ((physicalDifferential_continuous hf q).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨hb, hr⟩ := physical_components_integrable hp hf q
  rw [(physicalMean_hasFDerivAt hp hf q).fderiv, ContinuousLinearMap.integral_apply hd]
  simp only [physicalDifferential_apply]
  rw [integral_add (hb.inner_const _) (hr.mul_const _), integral_mul_const]
  congr 1
  rw [physicalBase, real_inner_comm, ← integral_inner hb]
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => real_inner_comm _ _

end HotSpots.Barrel
