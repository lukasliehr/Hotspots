import HotSpots.Foundations.FiniteBaseNormalization
import HotSpots.Foundations.CompactMaximumScaling
import HotSpots.Foundations.PolynomialBarrelUniformHeat

/-! Positive maximum normalization preserves the actual heat maxima with their exact scale. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.FiniteWeightedBase
open WeightedSobolev Barrel.PolynomialBase
variable {T r : ℝ} (W : FiniteWeightedBase T r)
local instance scalingBaseCompact : CompactSpace (closure W.domain) :=
  isCompact_iff_compactSpace.mp W.base.domain.2.2.1.isCompact_closure
local instance scalingBaseFinite : IsFiniteMeasure (volume.restrict W.domain) :=
  bounded_domain_finite W.base.domain.2.2.1

theorem maximum_signed : maxOn (closure W.domain) W.phi = W.maximum := by
  have hcomp := W.base.domain.2.2.1.isCompact_closure
  have hn := W.base.domain.1.mono subset_closure
  have hlu := StatementAudit.maxOn_isLUB hcomp hn W.continuous
  have hla := StatementAudit.maxOn_isLUB hcomp hn W.continuous.abs
  apply le_antisymm
  · apply hlu.2
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (hla.1 ⟨x, hx, rfl⟩)
  · obtain ⟨x, hx, he⟩ := StatementAudit.maxOn_attained hcomp hn W.normalized_continuous
    rw [W.normalized_maximum] at he
    have he' : W.phi x = W.maximum := (div_eq_one_iff_eq (show W.maximum ≠ 0 from W.maximum_pos.ne')).mp he
    rw [← he']
    exact hlu.1 ⟨x, hx, rfl⟩

theorem normalized_continuousRestriction :
    continuousRestriction (closure W.domain) W.normalized =
      W.maximum⁻¹ • baseProfile W.phi W.continuous := by
  ext x
  rw [continuousRestriction_apply W.normalized_continuous]
  change W.phi x / W.maximum = W.maximum⁻¹ * W.phi x
  ring

theorem normalized_heat_profile (z : ℝ × Space W.dimension) :
    W.base.heatProfile W.base.value (continuousRestriction (closure W.domain) W.normalized) z =
      W.maximum⁻¹ * W.base.heatProfile W.base.value (baseProfile W.phi W.continuous) z := by
  have he : W.base.baseHeat z.1.toNNReal (continuousRestriction (closure W.domain) W.normalized) =
      W.maximum⁻¹ • W.base.baseHeat z.1.toNNReal (baseProfile W.phi W.continuous) := by
    rw [W.normalized_continuousRestriction]
    exact map_smul _ _ _
  unfold heatProfile
  rw [he]
  by_cases hx : z.2 ∈ closure W.domain
  · rw [closureExtend_apply _ hx, closureExtend_apply _ hx]
    change Real.exp _ * (W.maximum⁻¹ * _) = W.maximum⁻¹ * (Real.exp _ * _)
    ring
  · simp only [closureExtend, dif_neg hx, mul_zero]

theorem normalized_heat_maximum {S : Set (ℝ × Space W.dimension)} (hS : IsCompact S)
    (hn : S.Nonempty)
    (hf : ContinuousOn (W.base.heatProfile W.base.value (baseProfile W.phi W.continuous)) S) :
    sSup ((W.base.heatProfile W.base.value (continuousRestriction (closure W.domain) W.normalized)) '' S) =
      W.maximum⁻¹ * sSup ((W.base.heatProfile W.base.value (baseProfile W.phi W.continuous)) '' S) := by
  have he := funext W.normalized_heat_profile
  rw [he]
  exact compact_sSup_mul hS hn hf (inv_nonneg.mpr W.maximum_pos.le)

end HotSpots.FiniteWeightedBase
