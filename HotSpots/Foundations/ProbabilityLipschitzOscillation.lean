import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! A Lipschitz function on the support of a probability measure differs
from its invariant mean by at most its Lipschitz constant times the diameter. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal

namespace HotSpots

theorem norm_sub_integral_le_of_lipschitzOn
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Set X} {F : X → ℝ} {L : ℝ≥0} {Δ : ℝ}
    (hF : Integrable F μ) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    (hLip : LipschitzOnWith L F S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ Δ)
    {x : X} (hx : x ∈ S) :
    ‖F x - ∫ y, F y ∂μ‖ ≤ (L : ℝ) * Δ := by
  have heq : F x - ∫ y, F y ∂μ = ∫ y, (F x - F y) ∂μ := by
    rw [integral_sub (integrable_const _) hF, integral_const]
    simp
  rw [heq]
  have hbound := norm_integral_le_of_norm_le_const
    (μ := μ) (C := (L : ℝ) * Δ) (f := fun y => F x - F y) (by
      filter_upwards [hμ] with y hy
      have hdist := hLip.dist_le_mul x hx y hy
      exact hdist.trans (mul_le_mul_of_nonneg_left (hdiam x hx y hy) L.coe_nonneg))
  simpa using hbound

end HotSpots
