import HotSpots.Regularity.SmoothHeat.RegularSublevelStepOrder
import HotSpots.Heat.Semigroup.FormEulerLimit
import HotSpots.Heat.Semigroup.LpClosedOrder

/-! Actual spectral heat inherits the regular-sublevel resolvent bound
through the proved Euler limit. The spectrum is the actual form spectrum. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
variable {n : ℕ} {q : Space (n + 1) → ℝ} {c : ℝ}

theorem regular_sublevel_heat_norm_le (hq : ContDiff ℝ ∞ q)
    (hb : Bornology.IsBounded {y | q y < c}) (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hn : ({y | q y < c} : Set _).Nonempty) (W : Weight {y | q y < c})
    (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))
    (t : ℝ≥0) (f : ScalarL2 W) (B : ℝ) (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ B) :
    ∀ᵐ x ∂W.measure,
      ‖Spectral.heat s.basis (Variational.formValue (scalarMap W) s)
        (Variational.formValue_nonneg _ s (scalarMap_norm_le_one W)) t f x‖ ≤ B := by
  change ∀ᵐ x ∂W.measure, ‖Variational.heatOperator (scalarMap W) s (scalarMap_norm_le_one W) t f x‖ ≤ B
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [Variational.heatOperator_zero, ContinuousLinearMap.id_apply] using hf
  · apply OrderL2.norm_bound_of_tendsto
      (Variational.eulerApprox_tendsto (scalarMap W) s (scalarMap_norm_le_one W) t ht f) B
    intro k
    exact OrderL2.ae_mem_iterate
      (neumannStep W ((t : ℝ) / (k + 1)) (div_pos ht (by positivity))) {x | ‖x‖ ≤ B}
      (fun g hg => regular_sublevel_step_norm_le hq hb hr W hn _ _ g B hg) f hf (k + 1)

end HotSpots.WeightedSobolev
