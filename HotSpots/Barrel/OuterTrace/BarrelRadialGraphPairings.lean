import HotSpots.Barrel.OuterTrace.BarrelSmoothRayGreen
import HotSpots.Regularity.BoundaryH2.L2RawEstimates

/-! The original graph pairings for radial data, with actual L2 coefficients. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped ENNReal NNReal Topology ContDiff

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hD : IsBoundedConvexDomain D)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]

local notation "V" => W.onBarrel p ho hR

theorem radialGraph_energy {b : Space p → ℝ} (hb : ContDiff ℝ 2 b)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    energy V (radialGraph W ho hR hD hb) (ofHasH1Gradient V hf) =
      ∫ z, inner ℝ (gradient b (fiberMap k p z)) (fiberMap k p (G z)) ∂(V).measure := by
  rw [energy_integral]
  apply integral_congr_ae
  filter_upwards [radialGraph_gradient W ho hR hD hb, gradient_ofHasH1Gradient V hf] with z hbz hG
  rw [hbz, hG, fiberInclusion_inner]

include hD in
theorem radialGraph_energy_integrable {b : Space p → ℝ} (hb : ContDiff ℝ 2 b)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    Integrable (fun z => inner ℝ (gradient b (fiberMap k p z)) (fiberMap k p (G z))) (V).measure := by
  apply (L2.integrable_inner (𝕜 := ℝ) (gradientMap V (radialGraph W ho hR hD hb))
    (gradientMap V (ofHasH1Gradient V hf))).congr
  filter_upwards [radialGraph_gradient W ho hR hD hb, gradient_ofHasH1Gradient V hf] with z hbz hG
  rw [hbz, hG, fiberInclusion_inner]

theorem radialBulk_inner {b : Space p → ℝ} (hb : ContDiff ℝ 2 b)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    inner ℝ (radialBulkL2 W ho hR hD hb) (scalarMap V (ofHasH1Gradient V hf)) =
      -(∫ z, (Δ b) (fiberMap k p z) * f z ∂(V).measure) := by
  rw [L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [radialBulkL2_ae W ho hR hD hb, scalar_ofHasH1Gradient V hf] with z hbz hfz
  rw [hbz, hfz]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

include hD in
theorem radialBulk_product_integrable {b : Space p → ℝ} (hb : ContDiff ℝ 2 b)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    Integrable (fun z => (Δ b) (fiberMap k p z) * f z) (V).measure := by
  have hL : MemLp (fun z => (Δ b) (fiberMap k p z)) 2 (V).measure := by
    exact (V).memLp_iff.mpr (bounded_continuous_memLp (domain_open p ho hR)
      (domain_bounded p hD.2.2.1 hR)
      (((ambient_laplacian_continuous hb).comp (fiberMap k p).continuous).continuousOn))
  exact hL.integrable_mul ((V).memLp_iff.mpr hf.1)

end HotSpots.Barrel
