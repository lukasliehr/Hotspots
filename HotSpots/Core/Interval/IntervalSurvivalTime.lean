import HotSpots.Core.Interval.IntervalHeatDerivative
import Mathlib.MeasureTheory.Function.LpOrder

/-! Survival decreases in time. Its strong time derivative is nonpositive
in the actual L2 order, which is the source of spatial monotonicity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.OrderL2

theorem derivative_nonpositive {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ → Lp ℝ 2 μ} {q' : Lp ℝ 2 μ} {t : ℝ}
    (hd : HasDerivAt q q' t)
    (horder : ∀ r, 0 < r → ∀ᵐ x ∂μ, q (t + r) x ≤ q t x) :
    ∀ᵐ x ∂μ, q' x ≤ 0 := by
  have hn : q' ≤ 0 := by
    apply isClosed_Iic.mem_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with r hr
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [horder r hr, Lp.coeFn_sub (q (t + r)) (q t),
      Lp.coeFn_smul r⁻¹ (q (t + r) - q t), Lp.coeFn_zero ℝ 2 μ] with x hx hs hm hz
    rw [hm, Pi.smul_apply, smul_eq_mul, hs, Pi.sub_apply, hz, Pi.zero_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (sub_nonpos.mpr hx)
  filter_upwards [(Lp.coeFn_le _ _).mpr hn, Lp.coeFn_zero ℝ 2 μ] with x hx hz
  simpa only [hz, Pi.zero_apply] using hx

end HotSpots.OrderL2
namespace HotSpots.Interval
open WeightedSobolev
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

def survival (t : ℝ≥0) : ScalarL2 W := mixedHeat hA W t (FiniteMean.oneL2 W.measure)

theorem survival_bounds (t : ℝ≥0) : ∀ᵐ x ∂W.measure, survival hA W t x ∈ Icc 0 1 :=
  mixedHeat_one_bounds hA W t

theorem survival_add_le (t s : ℝ≥0) :
    ∀ᵐ x ∂W.measure, survival hA W (t + s) x ≤ survival hA W t x := by
  have hi : ∀ᵐ x ∂W.measure, survival hA W s x ≤ FiniteMean.oneL2 W.measure x := by
    filter_upwards [survival_bounds hA W s, FiniteMean.oneL2_ae W.measure] with x hx he
    rw [he]
    exact hx.2
  have hh := mixedHeat_order hA W t _ _ hi
  simpa only [survival, mixedHeat_add, ContinuousLinearMap.comp_apply] using hh

theorem survival_antitone {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ x ∂W.measure, survival hA W t x ≤ survival hA W s x := by
  simpa only [add_tsub_cancel_of_le hst] using survival_add_le hA W s (t - s)

theorem survival_derivative_nonpositive {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂W.measure, heatCurveDerivative hA W (FiniteMean.oneL2 W.measure) t x ≤ 0 := by
  apply OrderL2.derivative_nonpositive (heatCurve_hasDerivAt hA W _ ht)
  intro r hr
  exact survival_antitone hA W (Real.toNNReal_le_toNNReal (by linarith))

end HotSpots.Interval
