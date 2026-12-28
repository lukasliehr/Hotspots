import HotSpots.Heat.Approximation.ChangedHeatOperators

/-! Operator-norm heat convergence under uniformly changing relative weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.WeightedSobolev

variable {ι : Type*} {l : Filter ι} {δ : ι → ℝ}

theorem weightComparisonConstant_tendsto (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => weightComparisonConstant (δ i)) l (𝓝 1) := by
  have hr := ((tendsto_const_nhds (x := (1 : ℝ))).add hδ).div (tendsto_const_nhds.sub hδ)
    (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hs := (Real.continuous_sqrt.tendsto ((1 + 0) / (1 - 0))).comp hr
  simpa only [weightComparisonConstant, Function.comp_def, Pi.div_apply, add_zero, sub_zero, div_one, Real.sqrt_one] using! hs

theorem weightResolventError_tendsto (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => 2 * δ i / (1 - δ i)) l (𝓝 0) := by
  simpa only [Pi.div_apply, mul_zero, sub_zero, zero_div] using!
    (hδ.const_mul 2).div (tendsto_const_nhds.sub hδ) (by norm_num : (1 : ℝ) - 0 ≠ 0)

variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (V : ℕ → Weight D)
  (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

/-- First keep the power fixed; the bound includes every outer primed power. -/
theorem changedStep_power_tendsto {δ : ℕ → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hlim : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ j, ∀ᵐ x ∂W.measure, |(W.relativeDensity (V j) x : ℝ) - 1| ≤ δ j)
    (h : ℝ) (hh : 0 < h) (N : ℕ) :
    Tendsto (fun j => changedStep W (V j) h hh ^ N) atTop (𝓝 (neumannStep W h hh ^ N)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun j => (N : ℝ) * weightComparisonConstant (δ j) * (2 * δ j / (1 - δ j)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ((weightComparisonConstant_tendsto hlim).const_mul (N : ℝ)).mul
      (weightResolventError_tendsto hlim)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with j hj
  exact changedStep_power_difference W (V j) (hδ j) hj (hclose j) h hh N

theorem weight_heat_tendsto {δ : ℕ → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hlim : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ j, ∀ᵐ x ∂W.measure, |(W.relativeDensity (V j) x : ℝ) - 1| ≤ δ j)
    (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun j => changedHeat W (V j) hd ho hb hc hn t) atTop
      (𝓝 (neumannHeat W hd ho hb hc hn t)) := by
  let a (N j : ℕ) := changedStep W (V j) ((t : ℝ) / (N + 1)) (div_pos ht (by positivity)) ^ (N + 1)
  let b (N : ℕ) := neumannStep W ((t : ℝ) / (N + 1)) (div_pos ht (by positivity)) ^ (N + 1)
  apply OperatorLimit.tendsto_of_uniform_approximation _ _ a b (fun N => 2 * Spectral.eulerError N)
  · simpa only [mul_zero] using Spectral.eulerError_tendsto.const_mul 2
  · intro N
    filter_upwards [hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
      (weightComparisonConstant_tendsto hlim).eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))]
      with j hj hC
    rw [norm_sub_rev]
    exact (changedHeat_euler_opNorm W (V j) hd ho hb hc hn (hδ j) hj (hclose j) t ht N).trans
      (mul_le_mul_of_nonneg_right hC.le (Spectral.eulerError_nonneg N))
  · intro N
    exact (neumannHeat_euler_opNorm W hd ho hb hc hn t ht N).trans (by nlinarith [Spectral.eulerError_nonneg N])
  · intro N
    exact changedStep_power_tendsto W V hδ hlim hclose _ _ (N + 1)

/-- Original a.e. density-ratio convergence implies convergence in the base operator norm. -/
theorem actual_weight_heat_convergence {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ j, ∀ᵐ x ∂volume.restrict D,
      |((V j).density x : ℝ) / (W.density x : ℝ) - 1| ≤ δ j)
    (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun j => ‖changedHeat W (V j) hd ho hb hc hn t - neumannHeat W hd ho hb hc hn t‖)
      atTop (𝓝 0) := by
  have hmax : Tendsto (fun j => max (δ j) 0) atTop (𝓝 0) := by
    simpa only [max_self] using hlim.max (tendsto_const_nhds (x := (0 : ℝ)))
  apply tendsto_iff_norm_sub_tendsto_zero.mp
  apply weight_heat_tendsto W V hd ho hb hc hn (fun j => le_max_right (δ j) 0) hmax ?_ t ht
  intro j
  apply (W.relativeDensity_close_iff (V j)).mpr
  filter_upwards [hclose j] with x hx
  exact hx.trans (le_max_left _ _)

end HotSpots.WeightedSobolev
