import HotSpots.Barrel.Angular.BarrelAngularRepresentative
import HotSpots.Barrel.OuterTrace.BarrelGraphRayTraceBoundary
import HotSpots.Heat.Gradient.HeatLipschitzLimits

/-! A radial barrel graph with a Lipschitz closure representative admits a
global Lipschitz representative whose spherical average agrees pointwise on
the whole barrel closure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)}
  (W : BaseWeight D) (ho : IsOpen D) {R : Space k → ℝ}
  (hR : ContinuousOn R (closure D)) (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]

theorem exists_global_radial_lipschitz_representative
    {u : graph (W.onBarrel p ho hR)} {L : ℝ≥0} {M : ℝ}
    (hclosure : ClosureLipschitz (W.onBarrel p ho hR) L M
      (scalarMap (W.onBarrel p ho hR) u))
    (hradial : angularProjection hp ho hR W.measurable_ennDensity
      (scalarMap (W.onBarrel p ho hR) u) = scalarMap (W.onBarrel p ho hR) u) :
    ∃ F : Space (k + p) → ℝ,
      LipschitzWith L F ∧
      scalarMap (W.onBarrel p ho hR) u =ᵐ[(W.onBarrel p ho hR).measure] F ∧
      (∀ z ∈ closure (domain p D R), angularIntegral F z = F z) := by
  obtain ⟨f, hf, _, hrep⟩ := hclosure
  obtain ⟨F, hF, hext⟩ := hf.extend_real
  have hrepF : scalarMap (W.onBarrel p ho hR) u =ᵐ[(W.onBarrel p ho hR).measure] F := by
    filter_upwards [hrep,
      (W.onBarrel p ho hR).ae_iff.mpr
        (ae_restrict_mem (domain_open p ho hR).measurableSet)] with z hz hzK
    exact hz.trans (hext (subset_closure hzK))
  have hang := angularProjection_of_representative hp ho hR W.measurable_ennDensity
    (scalarMap (W.onBarrel p ho hR) u) hrepF
  rw [hradial] at hang
  have hae : angularIntegral F =ᵐ[volume.restrict (domain p D R)] F :=
    (W.onBarrel p ho hR).ae_iff.mp (hang.symm.trans hrepF)
  have heq : EqOn (angularIntegral F) F (closure (domain p D R)) :=
    DomainBasics.continuous_representatives_agree (domain_open p ho hR)
      (angularIntegral_lipschitz hp hF).continuous.continuousOn
      hF.continuous.continuousOn hae
  exact ⟨F, hF, hrepF, fun z hz => heq hz⟩

end HotSpots.Barrel
