import HotSpots.Barrel.OuterTrace.BarrelNormalizedRadius
import HotSpots.Barrel.OuterTrace.BarrelCollarSupport
import HotSpots.Barrel.OuterTrace.CollarCutoff
import HotSpots.Barrel.OuterTrace.BoundedWeakMultiplier

/-! Actual cutoff weak pairs supported away from the outer barrel interface. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Barrel
variable {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}

def radialCutoff (R : Space k → ℝ) (delta : ℝ≥0) (z : Space (k + p)) : ℝ :=
  CollarCutoff.value delta (normalizedRadius R z)

theorem radialCutoff_bounds (R : Space k → ℝ) (delta : ℝ≥0) (z : Space (k + p)) :
    0 ≤ radialCutoff R delta z ∧ radialCutoff R delta z ≤ 1 :=
  CollarCutoff.bounds delta _

theorem radialCutoff_zero_outside_inner
    (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ closure D, 0 < R x)
    {delta : ℝ≥0} (hd0 : 0 < delta) (hd1 : (delta : ℝ) < 1)
    {z : Space (k + p)} (hz : z ∈ domain p D R)
    (hnot : z ∉ innerBarrelSupport p D R delta) :
    radialCutoff R delta z = 0 := by
  have hr : 0 < R (baseMap k p z) := hpos _ (subset_closure hz.1)
  apply CollarCutoff.eq_zero hd0
  apply le_of_lt
  apply (lt_div_iff₀ hr).mpr
  by_contra hn
  apply hnot
  apply (mem_innerBarrelSupport hR hpos hd1).mpr
  exact ⟨subset_closure hz.1, not_lt.mp hn⟩

theorem radialCutoff_hasH1Gradient
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {L m C delta : ℝ≥0} (hm : 0 < m) (hd : 0 < delta)
    (hR : LipschitzOnWith L R (closure D))
    (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
    (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ)) :
    HasH1Gradient (domain p D R) (radialCutoff (p := p) R delta)
      (gradient (radialCutoff (p := p) R delta)) :=
  CollarCutoff.comp_hasH1Gradient (domain_open p ho hR.continuousOn)
    (domain_bounded p hb hR.continuousOn) hd
    (normalizedRadius_lipschitz hm hR hlower hupper)

theorem radialCutoff_gradient_bound (ho : IsOpen D)
    {L m C delta : ℝ≥0} (hm : 0 < m) (hd : 0 < delta)
    (hR : LipschitzOnWith L R (closure D))
    (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
    (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ))
    {z : Space (k + p)} (hz : z ∈ domain p D R) :
    ‖gradient (radialCutoff (p := p) R delta) z‖ ≤
      ((delta⁻¹ * normalizedRadiusConstant k p L m C : ℝ≥0) : ℝ) :=
  CollarCutoff.comp_gradient_bound (domain_open p ho hR.continuousOn) hd
    (normalizedRadius_lipschitz hm hR hlower hupper) hz

theorem radialCutoff_mul_zero_extension
    (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
    (hpos : ∀ x ∈ closure D, 0 < R x)
    {L m C delta : ℝ≥0} (hm : 0 < m) (hd0 : 0 < delta) (hd1 : (delta : ℝ) < 1)
    (hR : LipschitzOnWith L R (closure D))
    (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
    (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ))
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    HasH1Gradient (outerCylinder p D)
      ((domain p D R).indicator (fun z => radialCutoff R delta z * f z))
      ((domain p D R).indicator (fun z =>
        radialCutoff R delta z • G z + f z • gradient (radialCutoff R delta) z)) := by
  have oK := domain_open p hD.2.1 hR.continuousOn
  have bK := domain_bounded p hD.2.2.1 hR.continuousOn
  have cK := domain_convex p hD.2.2.2 hconc
  have nK := domain_nonempty p hD.1 hpos
  have hc := radialCutoff_hasH1Gradient (p := p) hD.2.1 hD.2.2.1 hm hd0 hR hlower hupper
  have hcb : ∀ᵐ z ∂volume.restrict (domain p D R), ‖radialCutoff R delta z‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (radialCutoff_bounds R delta z).1]
      exact (radialCutoff_bounds R delta z).2
  have hgb : ∀ᵐ z ∂volume.restrict (domain p D R),
      ‖gradient (radialCutoff R delta) z‖ ≤
        ((delta⁻¹ * normalizedRadiusConstant k p L m C : ℝ≥0) : ℝ) := by
    filter_upwards [ae_restrict_mem oK.measurableSet] with z hz
    exact radialCutoff_gradient_bound hD.2.1 hm hd0 hR hlower hupper hz
  have hmul := hf.bounded_weak_mul oK bK cK nK hc hcb hgb
  apply inner_supported_zero_extension hD.2.1 hD.2.2.1 hR.continuousOn hpos hd0 hd1 hmul
  filter_upwards [ae_restrict_mem oK.measurableSet] with z hz
  intro hn
  rw [radialCutoff_zero_outside_inner hR.continuousOn hpos hd0 hd1 hz hn, zero_mul]

end HotSpots.Barrel
