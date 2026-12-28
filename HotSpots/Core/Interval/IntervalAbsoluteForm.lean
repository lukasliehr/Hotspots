import HotSpots.Core.Interval.IntervalRealPair

/-! The absolute value of a classical mixed representative is an actual
zero-trace graph element with the same scalar norm and gradient energy. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine.ClassicalFlux

theorem value_hasDerivAt_ae {A μ : ℝ} {w f g : ℝ → ℝ}
    (c : ClassicalFlux A μ w f g) (hp : ∀ t ∈ Icc 0 A, 0 < w t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 A), HasDerivAt c.value (g t) t := by
  filter_upwards [c.flux_ae, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hd := (c.value_derivative t (Ioo_subset_Icc_self htI)).hasDerivAt
    (Icc_mem_nhds htI.1 htI.2)
  rw [ht, mul_div_cancel_left₀ _ (hp t (Ioo_subset_Icc_self htI)).ne'] at hd
  exact hd

end HotSpots.RealLine.ClassicalFlux

namespace HotSpots.Interval

open RealLine WeightedSobolev

theorem exists_absolute_mixed_pair {A μ : ℝ} (hA : 0 < A)
    (W : Weight (domain A)) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    (u : graph W)
    (c : ClassicalFlux A μ w (scalarMap W u ∘ point) (coordinate ∘ gradientMap W u ∘ point))
    (hc0 : c.value 0 = 0) :
    ∃ v : graph W, v ∈ mixedSpace hA W ∧
      (scalarMap W v ∘ point) =ᵐ[volume.restrict (Ioo 0 A)] (fun t => |c.value t|) ∧
      energy W v v = energy W u u ∧ ‖scalarMap W v‖ ^ 2 = ‖scalarMap W u‖ ^ 2 := by
  obtain ⟨habs, hsq⟩ := abs_weak_derivative hA.le
    (c.value_contDiff.of_le (by norm_num) : ContDiffOn ℝ 1 c.value (Icc 0 A))
    (c.hasWeakDerivative hA hw hp).2.1 (c.value_hasDerivAt_ae hp)
  have hz : ZeroLeft A (fun t => |c.value t|) :=
    ⟨_, abs_ac_of_contDiffOn hA.le (c.value_contDiff.of_le (by norm_num)),
      EventuallyEq.rfl, by rw [hc0, abs_zero]⟩
  refine ⟨ofRealPair W habs, real_test_mem_mixed hA W habs hz,
    ofRealPair_scalar W habs, ?_, ?_⟩
  · rw [ofRealPair_energy W w hIntegral habs, graph_energy_real W w hIntegral u]
    apply integral_congr_ae
    filter_upwards [hsq] with t ht
    change (deriv (fun t => |c.value t|) t) ^ 2 =
      (coordinate (gradientMap W u (point t))) ^ 2 at ht
    rw [ht]
  · rw [ofRealPair_scalar_norm W w hIntegral habs, graph_scalar_norm_real W w hIntegral u]
    apply integral_congr_ae
    filter_upwards [c.value_ae] with t ht
    change c.value t = scalarMap W u (point t) at ht
    rw [sq_abs, ht]

end HotSpots.Interval
