import HotSpots.Barrel.OuterTrace.BarrelExponentialBounds

/-! The explicit exponential as an actual graph supersolution. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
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

def exponentialGraph (T c : ℝ) : graph V :=
  radialGraph W ho hR hD ((exponentialBarrier_contDiff p T c).of_le (by decide))

theorem exponentialGraph_scalar (T c : ℝ) :
    scalarMap V (exponentialGraph W ho hR hD T c) =ᵐ[(V).measure]
      fiberFunction (exponentialBarrier p T c) := radialGraph_scalar W ho hR hD _

theorem exponentialGraph_trace_bounds {T c : ℝ} (hc : 0 ≤ c)
    (hCT : (C : ℝ) ^ 2 ≤ 2 * T * p) :
    ∀ᵐ y ∂rayParameterMeasure p D R W.ennDensity,
      1 ≤ Tr (exponentialGraph W ho hR hD T c) y ∧
        Tr (exponentialGraph W ho hR hD T c) y ≤ Real.exp (c * T) := by
  have ht := graphRayTrace_of_continuous_rep hp W ho hR
    (fun x hx => hpositive x (subset_closure hx)) hbound
    (barrel_smoothGraphDensity W ho hR hD hconc hpositive) hpositive
    (exponentialGraph W ho hR hD T c)
    (fiberFunction_contDiff (exponentialBarrier_contDiff p T c)).continuous.continuousOn
    (exponentialGraph_scalar W ho hR hD T c)
  change Tr (exponentialGraph W ho hR hD T c) =ᵐ[rayParameterMeasure p D R W.ennDensity]
    (fun y => fiberFunction (exponentialBarrier p T c) (rayAssembly D R (1, y))) at ht
  filter_upwards [ht, rayParameter_ae_base ho W.ennDensity] with y hy hyD
  change 1 ≤ Tr (exponentialGraph W ho hR hD T c) y ∧
    Tr (exponentialGraph W ho hR hD T c) y ≤ Real.exp (c * T)
  rw [hy]
  exact barrel_exponentialBarrier_bounds hp hbound hc hCT
    (ray_mem_closure hR hpositive hyD ⟨by norm_num, le_rfl⟩)

include hp hbound in
theorem exponentialGraph_scalar_bounds {T c : ℝ} (hc : 0 ≤ c)
    (hCT : (C : ℝ) ^ 2 ≤ 2 * T * p) :
    ∀ᵐ z ∂(V).measure, 1 ≤ scalarMap V (exponentialGraph W ho hR hD T c) z ∧
      scalarMap V (exponentialGraph W ho hR hD T c) z ≤ Real.exp (c * T) := by
  filter_upwards [exponentialGraph_scalar W ho hR hD T c,
    (V).ae_iff.mpr (ae_restrict_mem (domain_open p ho hR).measurableSet)] with z hz hzD
  rw [hz]
  exact barrel_exponentialBarrier_bounds hp hbound hc hCT (subset_closure hzD)


theorem exponentialGraph_weak_supersolution {T c L lam : ℝ}
    (hL : 0 ≤ L) (hc : L + 1 < c)
    (hCT : (C : ℝ) ^ 2 ≤ 2 * T * p)
    (hlarge : 2 * c ^ 2 * T / p ≤ c - L - 1) (hlam : lam ≤ L)
    (v : graph V) (hv : ∀ᵐ z ∂(V).measure, 0 ≤ scalarMap V v z) (hv0 : Tr v = 0) :
    (∫ z, scalarMap V v z ∂(V).measure) ≤
      energy V (exponentialGraph W ho hR hD T c) v -
        lam * inner ℝ (scalarMap V (exponentialGraph W ho hR hD T c)) (scalarMap V v) := by
  letI : IsFiniteMeasure (V).measure := by
    change IsFiniteMeasure (weightedVolume p D R W.ennDensity)
    infer_instance
  let hb : ContDiff ℝ 2 (exponentialBarrier p T c) :=
    (exponentialBarrier_contDiff p T c).of_le (by decide)
  let F := scalarMap V v
  let A := radialBulkL2 W ho hR hD hb
  let B := scalarMap V (exponentialGraph W ho hR hD T c)
  have hgreen : energy V (exponentialGraph W ho hR hD T c) v = inner ℝ A F :=
    ambient_radial_green_zero_trace hp W ho hR hD hconc hpositive hbound hb
      (radialExponential_radial _ _) v hv0
  have hAI := L2.integrable_inner (𝕜 := ℝ) A F
  have hBI := L2.integrable_inner (𝕜 := ℝ) B F
  have hcomp : ∀ᵐ z ∂(V).measure, F z ≤ inner ℝ (A z) (F z) -
      lam * inner ℝ (B z) (F z) := by
    filter_upwards [radialBulkL2_ae W ho hR hD hb, exponentialGraph_scalar W ho hR hD T c,
      hv, (V).ae_iff.mpr (ae_restrict_mem (domain_open p ho hR).measurableSet)]
      with z hzA hzB hzv hzD
    have hrad : ‖fiberMap k p z‖ ^ 2 ≤ 2 * T * p :=
      ((pow_le_pow_left₀ (norm_nonneg _) (fiber_norm_le_on_closure hbound (subset_closure hzD)) 2).trans hCT)
    have hr := exponentialBarrier_residual hp hL hc hlarge hlam hrad
    have hm := mul_le_mul_of_nonneg_right hr hzv
    change scalarMap V v z ≤ inner ℝ
      (radialBulkL2 W ho hR hD hb z) (scalarMap V v z) -
      lam * inner ℝ (scalarMap V (exponentialGraph W ho hR hD T c) z) (scalarMap V v z)
    rw [hzA, hzB]
    simp only [RCLike.inner_apply, conj_trivial, fiberFunction] at *
    nlinarith
  have hi := integral_mono_ae ((Lp.memLp F).integrable (by norm_num))
    (hAI.sub (hBI.const_mul lam)) hcomp
  dsimp only [Pi.sub_apply] at hi
  have hright : (∫ z, inner ℝ (A z) (F z) - lam * inner ℝ (B z) (F z) ∂(V).measure) =
      inner ℝ A F - lam * inner ℝ B F := by
    rw [L2.inner_def, L2.inner_def, integral_sub hAI (hBI.const_mul lam), integral_const_mul]
  rw [hgreen]
  exact hi.trans_eq hright

end HotSpots.Barrel
