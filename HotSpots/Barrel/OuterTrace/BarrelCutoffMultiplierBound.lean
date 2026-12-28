import HotSpots.Barrel.OuterTrace.BarrelRadialCutoff
import HotSpots.Barrel.OuterTrace.BarrelRayRadius
import HotSpots.Barrel.OuterTrace.BarrelZeroTraceRays
import HotSpots.Barrel.OuterTrace.RayCutoffMultiplierBound

/-! The extra gradient of the actual barrel cutoff is controlled by the
original ray derivative energy in the shrinking collar. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
open WeightedSobolev
variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ}
  (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {L m C : ℝ≥0} (hm : 0 < m) (hR : LipschitzOnWith L R (closure D))
  (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
  (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ))

local notation "V" => W.onBarrel p ho hR.continuousOn
local notation "ν" => rayParameterMeasure p D R W.ennDensity
local notation "Tr" => outerTrace hp W ho hR.continuousOn hD hconc hpositive
  (fun x hx => hupper x (subset_closure hx))
local notation "κ" => normalizedRadiusConstant k p L m C

include hm hlower in
theorem radialCutoff_multiplier_energy_bound
    {delta : ℝ≥0} (hd0 : 0 < delta) (hd1 : (delta : ℝ) < 1 / 4)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G)
    (hz : Tr (ofHasH1Gradient V hf) = 0) :
    (∫ z, ‖f z • gradient (radialCutoff R delta) z‖ ^ 2 ∂(V).measure) ≤
      4 * (κ : ℝ) ^ 2 * betaCollarFactor p *
        ∫ z, ‖rayDerivative D R G z‖ ^ 2
          ∂((beta p).restrict (Ioo (1 - 2 * (delta : ℝ)) 1)).prod ν := by
  have hpos : ∀ x ∈ D, 0 < R x := fun x hx => hpositive x (subset_closure hx)
  have hb : ∀ x ∈ D, R x ≤ (C : ℝ) := fun x hx => hupper x (subset_closure hx)
  have oK := domain_open p ho hR.continuousOn
  have bK := domain_bounded p hD.2.2.1 hR.continuousOn
  have cK := domain_convex p hD.2.2.2 hconc
  have nK := domain_nonempty p hD.1 hpositive
  have hcoef := radialCutoff_hasH1Gradient (p := p) ho hD.2.2.1 hm hd0 hR hlower hupper
  have hcoefW := (V).memLp_iff.mpr hcoef.2.1
  have hcoefBound : ∀ᵐ z ∂(V).measure,
      ‖gradient (radialCutoff R delta) z‖ ≤ (κ : ℝ) / (delta : ℝ) := by
    apply (V).ae_iff.mpr
    filter_upwards [ae_restrict_mem oK.measurableSet] with z hzK
    have h := radialCutoff_gradient_bound ho hm hd0 hR hlower hupper hzK
    simpa only [NNReal.coe_mul, NNReal.coe_inv, div_eq_mul_inv, mul_comm] using h
  have hmul := L2VectorMultiplier.memLp _ hcoefW.1 hcoefBound ((V).memLp_iff.mpr hf.1)
  have hmp := rayAssembly_preserving ho hR.continuousOn hp hpos W.measurable_ennDensity
  have hpairs := weak_pair_ray_memLp hp W ho hR.continuousOn hpos hb hf
  have hH := (hcoefW.comp_measurePreserving hmp).1
  have hHb := hmp.quasiMeasurePreserving.ae hcoefBound
  have hzero := CollarCutoff.comp_gradient_zero_off_collar oK bK cK nK hd0
    (normalizedRadius_lipschitz hm hR hlower hupper)
  have hzeroW := (V).ae_iff.mpr hzero
  have hHz : ∀ᵐ z ∂(beta p).prod ν, z.1 ≤ 1 - 2 * (delta : ℝ) →
      gradient (radialCutoff R delta) (rayAssembly D R z) = 0 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hzeroW,
      normalizedRadius_rayAssembly_ae hp ho hpos W.ennDensity] with z hz0 hzr
    intro hs
    apply hz0
    rwa [hzr.2]
  have hsec : ∀ᵐ y ∂ν, ∃ F : ℝ → ℝ,
      AbsolutelyContinuousOnInterval F (1 - 2 * (delta : ℝ)) 1 ∧
      F =ᵐ[beta p] (fun s => f (rayAssembly D R (s, y))) ∧
      deriv F =ᵐ[volume.restrict (Ioo (1 - 2 * (delta : ℝ)) 1)]
        (fun s => rayDerivative D R G (s, y)) ∧ F 1 = 0 := by
    filter_upwards [outerTrace_zero_ray_sections hp W ho hR.continuousOn
      hD hconc hpositive hb hf hz] with y hy
    obtain ⟨F, hac, he, hd, _, _, h1⟩ := hy
    have ha : 1 - 2 * (delta : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      have hdr : 0 < (delta : ℝ) := by exact_mod_cast hd0
      constructor <;> linarith
    exact ⟨F, hac _ ha, he, hd _ ha, h1⟩
  have hi := ray_zero_endpoint_multiplier_bound ν hp
    (show 0 < (delta : ℝ) from hd0) hd1 (show 0 ≤ (κ : ℝ) from (κ).coe_nonneg)
    hpairs.1 hpairs.2 hH hHb hHz hsec
  have he := rayAssembly_integral ho hR.continuousOn hp hpos W.measurable_ennDensity
    (hmul.1.norm.pow 2)
  exact he.symm.trans_le hi

end HotSpots.Barrel
