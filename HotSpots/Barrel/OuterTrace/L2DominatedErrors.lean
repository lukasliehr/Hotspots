import HotSpots.Sobolev.WeakGradient.WeightedMeasure
import HotSpots.Sobolev.Cylinder.RealWeakDerivativeLimit

/-! Dominated restriction preserves L2 convergence, expressed in the
original measurable representatives for section weak-derivative limits. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HotSpots.L2Sections

theorem integral_errors_of_tendsto_dominated
    {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ ν : Measure α} {c : ℝ≥0∞} (hc : c ≠ ∞) (hμ : μ ≤ c • ν)
    {l : Filter ι} {F : ι → Lp E 2 ν} {f : Lp E 2 ν}
    (hF : Tendsto F l (𝓝 f)) :
    Tendsto (fun i => ∫ x, ‖F i x - f x‖ ^ 2 ∂μ) l (𝓝 0) := by
  let T : Lp E 2 ν →L[ℝ] Lp E 2 μ := Lp.LpToLpOfMeasureLeSMul hc hμ
  have ht := (T.continuous.tendsto f).comp hF
  have he (i : ι) : ‖T (F i) - T f‖ ^ 2 = ∫ x, ‖F i x - f x‖ ^ 2 ∂μ := by
    rw [BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (T (F i)) (T f),
      Lp.coeFn_LpToLpOfMeasureLeSMul hc hμ (F i),
      Lp.coeFn_LpToLpOfMeasureLeSMul hc hμ f] with x hx hFi hfi
    change ‖(T (F i) - T f) x‖ ^ 2 = _
    rw [hx]
    change ‖T (F i) x - T f x‖ ^ 2 = _
    rw [hFi, hfi]
  simpa only [Function.comp_def, he, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
    (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2

theorem weak_sections_of_dominated_tendsto
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    {K : Set ℝ} {μ : Measure (ℝ × β)} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hμ : (volume.restrict K).prod ν ≤ c • μ)
    {F G : ℕ → Lp ℝ 2 μ} {f g : Lp ℝ 2 μ}
    (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g))
    (hseq : ∀ n, ∀ᵐ y ∂ν, RealLine.HasWeakDerivative K
      (fun x => F n (x, y)) (fun x => G n (x, y))) :
    ∀ᵐ y ∂ν, RealLine.HasWeakDerivative K (fun x => f (x, y)) (fun x => g (x, y)) := by
  exact Interval.hasWeakDerivative_sections_of_approximation
    (fun n => (Lp.memLp (F n)).of_measure_le_smul hc hμ)
    ((Lp.memLp f).of_measure_le_smul hc hμ)
    (fun n => (Lp.memLp (G n)).of_measure_le_smul hc hμ)
    ((Lp.memLp g).of_measure_le_smul hc hμ)
    hseq (integral_errors_of_tendsto_dominated hc hμ hF)
      (integral_errors_of_tendsto_dominated hc hμ hG)

end HotSpots.L2Sections
