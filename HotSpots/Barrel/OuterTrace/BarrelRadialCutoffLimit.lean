import HotSpots.Barrel.OuterTrace.BarrelCutoffMultiplierBound
import HotSpots.Barrel.OuterTrace.CollarCutoffLimit
import HotSpots.Barrel.OuterTrace.ShrinkingCollarIntegral
import HotSpots.Barrel.OuterTrace.L2ZeroExtensionLimit
import HotSpots.Sobolev.Calculus.FixedMultiplierLimits

/-! The actual barrel cutoff sequence converges in both weak-gradient
components. Its extra gradient vanishes by the zero trace collar estimate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel
open WeightedSobolev
variable {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}

theorem radialCutoff_smul_error_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {L m C : ℝ≥0} (hm : 0 < m) (hR : LipschitzOnWith L R (closure D))
    (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
    (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ))
    {f : Space (k + p) → E} (hf : MemLp f 2 (volume.restrict (domain p D R))) :
    Tendsto (fun n => ∫ z in domain p D R,
      ‖radialCutoff R (CollarCutoff.width n) z • f z - f z‖ ^ 2) atTop (𝓝 0) := by
  apply CollarCutoff.smul_error_tendsto ?_ ?_ hf
  · filter_upwards [ae_restrict_mem (domain_open p ho hR.continuousOn).measurableSet] with z hz
    exact (normalizedRadius_mem_Ico hm (fun x hx => hlower x (subset_closure hx)) hz).2
  · intro n
    exact (radialCutoff_hasH1Gradient ho hb hm (CollarCutoff.width_pos n) hR hlower hupper).1.1

variable [NeZero p] (hp : 0 < p) (W : BaseWeight D)
  (ho : IsOpen D) (hD : IsBoundedConvexDomain D)
  (hconc : ConcaveOn ℝ (closure D) R) (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {L m C : ℝ≥0} (hm : 0 < m) (hR : LipschitzOnWith L R (closure D))
  (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
  (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ))

local notation "V" => W.onBarrel p ho hR.continuousOn
local notation "ν" => rayParameterMeasure p D R W.ennDensity
local notation "Tr" => outerTrace hp W ho hR.continuousOn hD hconc hpositive
  (fun x hx => hupper x (subset_closure hx))
local notation "κ" => normalizedRadiusConstant k p L m C

include hD hm hlower hupper in
theorem radialCutoff_multiplier_memLp {delta : ℝ≥0} (hd : 0 < delta)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    MemLp (fun z => f z • gradient (radialCutoff R delta) z) 2 (V).measure := by
  have hcoef := radialCutoff_hasH1Gradient (p := p) ho hD.2.2.1 hm hd hR hlower hupper
  have hbound : ∀ᵐ z ∂(V).measure,
      ‖gradient (radialCutoff R delta) z‖ ≤ ((delta⁻¹ * κ : ℝ≥0) : ℝ) := by
    apply (V).ae_iff.mpr
    filter_upwards [ae_restrict_mem (domain_open p ho hR.continuousOn).measurableSet] with z hz
    exact radialCutoff_gradient_bound ho hm hd hR hlower hupper hz
  exact L2VectorMultiplier.memLp _ ((V).memLp_iff.mpr hcoef.2.1).1 hbound
    ((V).memLp_iff.mpr hf.1)

include hm hlower in
theorem radialCutoff_multiplier_error_tendsto
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G)
    (hz : Tr (ofHasH1Gradient V hf) = 0) :
    Tendsto (fun n => ∫ z, ‖f z • gradient (radialCutoff R (CollarCutoff.width n)) z‖ ^ 2
      ∂(V).measure) atTop (𝓝 0) := by
  have hpairs := weak_pair_ray_memLp hp W ho hR.continuousOn
    (fun x hx => hpositive x (subset_closure hx))
    (fun x hx => hupper x (subset_closure hx)) hf
  have ha : Tendsto (fun n => 1 - 2 * (CollarCutoff.width n : ℝ)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (CollarCutoff.width_tendsto.const_mul 2)
  have ht := L2Sections.shrinking_upper_collar_integral hpairs.2.norm.integrable_sq ha
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => radialCutoff_multiplier_energy_bound hp W ho hD hconc hpositive
      hm hR hlower hupper (CollarCutoff.width_pos n) (CollarCutoff.width_lt_quarter n) hf hz)
  simpa only [mul_zero] using ht.const_mul (4 * (κ : ℝ) ^ 2 * betaCollarFactor p)

include hm hlower in
theorem radialCutoff_full_gradient_error_tendsto
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G)
    (hz : Tr (ofHasH1Gradient V hf) = 0) :
    Tendsto (fun n => ∫ z in domain p D R,
      ‖radialCutoff R (CollarCutoff.width n) z • G z +
        f z • gradient (radialCutoff R (CollarCutoff.width n)) z - G z‖ ^ 2)
      atTop (𝓝 0) := by
  have hc n := radialCutoff_hasH1Gradient (p := p) ho hD.2.2.1 hm
    (CollarCutoff.width_pos n) hR hlower hupper
  have hb n : ∀ᵐ z ∂volume.restrict (domain p D R),
      ‖radialCutoff R (CollarCutoff.width n) z‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (radialCutoff_bounds R _ z).1]
      exact (radialCutoff_bounds R _ z).2
  have hfirst := radialCutoff_smul_error_tendsto ho hD.2.2.1 hm hR hlower hupper hf.2.1
  have hmul n := radialCutoff_multiplier_memLp W ho hD hm hR hlower hupper
    (CollarCutoff.width_pos n) hf
  have hlast := (V).integral_norm_sq_tendsto_zero_toBase hmul
    (radialCutoff_multiplier_error_tendsto hp W ho hD hconc hpositive hm hR hlower hupper hf hz)
  have hlast' : Tendsto (fun n => ∫ z in domain p D R,
      ‖f z • gradient (radialCutoff R (CollarCutoff.width n)) z -
        (0 : Space (k + p))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_zero] using hlast
  have hsum := L2Composition.add_error_tendsto
    (fun n => L2Composition.bounded_smul_memLp (hc n).1.1 hf.2.1 (hb n))
    (fun n => (V).memLp_iff.mp (hmul n)) hf.2.1 MemLp.zero hfirst hlast'
  simpa only [Pi.zero_apply, add_zero] using hsum

end HotSpots.Barrel
