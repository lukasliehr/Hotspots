import HotSpots.Barrel.OuterTrace.BarrelRadialGraphPairings

/-! The radial boundary pairing uses the constructed outer trace. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped ENNReal NNReal Topology ContDiff

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

local notation "V" => W.onBarrel p ho hR
local notation "Tr" => outerTrace hp W ho hR hD hconc hpositive hbound
local notation "ν" => rayParameterMeasure p D R W.ennDensity

theorem radialBoundary_pairing {B : ℝ → ℝ} (hB : ContDiff ℝ 2 B)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G)
    (hfc : ContinuousOn f (closure (domain p D R))) :
    inner ℝ (radialBoundaryL2 hp W ho hR hD hpositive hB)
        (Tr (ofHasH1Gradient V hf)) =
      (∫ y, ((p : ℝ) * deriv B (R y.1) / R y.1) * f (rayAssembly D R (1, y)) ∂ν) ∧
    Integrable (fun y => ((p : ℝ) * deriv B (R y.1) / R y.1) *
      f (rayAssembly D R (1, y))) ν := by
  have ht := outerTrace_of_continuous_rep hp W ho hR hD hconc hpositive hbound
    (ofHasH1Gradient V hf) hfc (scalar_ofHasH1Gradient V hf)
  have he : (fun y => inner ℝ (radialBoundaryL2 hp W ho hR hD hpositive hB y)
      (Tr (ofHasH1Gradient V hf) y)) =ᵐ[ν]
      (fun y => ((p : ℝ) * deriv B (R y.1) / R y.1) * f (rayAssembly D R (1, y))) := by
    filter_upwards [radialBoundaryL2_ae hp W ho hR hD hpositive hB,
      ht, rayParameter_ae_base ho W.ennDensity] with y hy hty hyD
    rw [hy, hty, rayAssembly_apply hyD, mul_one]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨?_, (L2.integrable_inner (𝕜 := ℝ)
    (radialBoundaryL2 hp W ho hR hD hpositive hB) (Tr (ofHasH1Gradient V hf))).congr he⟩
  rw [L2.inner_def]
  exact integral_congr_ae he

end HotSpots.Barrel
