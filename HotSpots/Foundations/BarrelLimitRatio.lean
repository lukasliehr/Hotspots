import HotSpots.Foundations.FiniteBaseHeatScaling
import HotSpots.Foundations.RadialTimeImage

/-! The actual barrel limit ratio is precisely the finite base's normalized heat ratio. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.FiniteWeightedBase
open WeightedSobolev Barrel Barrel.PolynomialBase HeatLiftComparisonData
variable {T r : ℝ} (W : FiniteWeightedBase T r) (hT : 0 < T)
local instance limitRatioCompact : CompactSpace (closure W.domain) :=
  isCompact_iff_compactSpace.mp W.base.domain.2.2.1.isCompact_closure
local instance limitRatioFinite : IsFiniteMeasure (volume.restrict W.domain) :=
  bounded_domain_finite W.base.domain.2.2.1

theorem actual_limit_ratio
    (A : ActualSpectralLimit W.base hT W.u) (U : UniformTraceData W.base A W.phi) :
    (actualHeatLiftData W.base hT A U W.continuous).limitRatio =
      W.base.heatRatio T W.normalized := by
  let F := W.base.heatProfile W.base.value (baseProfile W.phi W.continuous)
  let S := Icc (0 : ℝ) T ×ˢ closure W.domain
  let V := Icc (0 : ℝ) T ×ˢ frontier W.domain
  have hF : ContinuousOn F S := W.base.heatProfile_continuousOn hT.le _ _
  have hsub : V ⊆ S := fun x hx => ⟨hx.1, frontier_subset_closure hx.2⟩
  have hS : IsCompact S := isCompact_Icc.prod W.base.domain.2.2.1.isCompact_closure
  have hV : IsCompact V := isCompact_Icc.prod (StatementAudit.frontier_compact W.base.domain)
  have hnS : S.Nonempty := (nonempty_Icc.mpr hT.le).prod (W.base.domain.1.mono subset_closure)
  have hnV : V.Nonempty := (nonempty_Icc.mpr hT.le).prod (base_frontier_nonempty W.base)
  have hfull : (actualHeatLiftData W.base hT A U W.continuous).fullLimitMaximum = sSup (F '' S) := by
    change sSup ((fun z : Space W.dimension × ℝ => F (T * (1 - z.2 ^ 2), z.1)) ''
      (closure W.domain ×ˢ Icc 0 1)) = sSup (F '' S)
    rw [radial_heat_image _ hT]
  have hvert : (actualHeatLiftData W.base hT A U W.continuous).verticalLimitMaximum = sSup (F '' V) := by
    change sSup ((fun z : Space W.dimension × ℝ => F (T * (1 - z.2 ^ 2), z.1)) ''
      (frontier W.domain ×ˢ Icc 0 1)) = sSup (F '' V)
    rw [radial_heat_image _ hT]
  have hout : (actualHeatLiftData W.base hT A U W.continuous).outerLimitMaximum = W.maximum :=
    W.maximum_signed
  have hnmax := W.normalized_heat_maximum hS hnS hF
  have hbmax := W.normalized_heat_maximum hV hnV (hF.mono hsub)
  have hM : 0 < W.maximum := W.maximum_pos
  have hden : max 1 (W.maximum⁻¹ * sSup (F '' V)) =
      W.maximum⁻¹ * max W.maximum (sSup (F '' V)) := by
    rw [mul_max_of_nonneg _ _ (inv_pos.mpr hM).le, inv_mul_cancel₀ hM.ne']
  rw [limitRatio, boundaryLimitMaximum, hfull, hout, hvert]
  unfold Barrel.PolynomialBase.heatRatio compactHeatRatio
  rw [hnmax, hbmax]
  change sSup (F '' S) / max W.maximum (sSup (F '' V)) =
    (W.maximum⁻¹ * sSup (F '' S)) / max 1 (W.maximum⁻¹ * sSup (F '' V))
  rw [hden, mul_div_mul_left _ _ (inv_ne_zero hM.ne')]

end HotSpots.FiniteWeightedBase
