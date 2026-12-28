import HotSpots.Barrel.OuterTrace.BarrelRadialCutoffLimit

/-! Zero extension of the actual outer-trace kernel to the full cylinder,
with the full ambient weak gradient extended by zero. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel
open WeightedSobolev
variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)}
  (W : BaseWeight D) (ho : IsOpen D) {R : Space k → ℝ}
  (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {L m C : ℝ≥0} (hm : 0 < m) (hR : LipschitzOnWith L R (closure D))
  (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
  (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ))

local notation "V" => W.onBarrel p ho hR.continuousOn
local notation "Tr" => outerTrace hp W ho hR.continuousOn hD hconc hpositive
  (fun x hx => hupper x (subset_closure hx))

include hm hlower in
theorem actual_outer_zero_extension
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G)
    (hz : Tr (ofHasH1Gradient V hf) = 0) :
    HasH1Gradient (outerCylinder p D)
      ((domain p D R).indicator f) ((domain p D R).indicator G) := by
  have hext n := radialCutoff_mul_zero_extension hD hconc hpositive hm
    (CollarCutoff.width_pos n)
    ((CollarCutoff.width_lt_quarter n).trans (by norm_num : (1 / 4 : ℝ) < 1))
    hR hlower hupper hf
  apply Sobolev.zero_extension_of_graph_limit
    (domain_open p ho hR.continuousOn).measurableSet
    (show domain p D R ⊆ outerCylinder p D from fun _ hz => hz.1) hext hf
  · simpa only [smul_eq_mul] using
      radialCutoff_smul_error_tendsto ho hD.2.2.1 hm hR hlower hupper hf.1
  · exact radialCutoff_full_gradient_error_tendsto hp W ho hD hconc hpositive
      hm hR hlower hupper hf hz

end HotSpots.Barrel
