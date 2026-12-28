import HotSpots.Core.Interval.IntervalGroundStability
import HotSpots.Core.Interval.IntervalBaselineOrdering

/-! Uniform convergence of both the normalized ground and its derivative.
The proof uses the explicit ODE stability estimate, without extracting subsequences. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.IntervalPerturbation

theorem groundState_tendstoUniformlyOn {A : ℝ} (hA : 0 < A) (a : ℝ) :
    TendstoUniformlyOn (fun ε => groundState hA a ε) (groundState hA a 0) (𝓝[≥] 0) (Icc 0 A) := by
  obtain ⟨ε₀, K, M, hε₀, _hK, _hM, hb⟩ := uniform_groundState_estimate hA a
  have he : Tendsto (fun ε => gronwallBound 0 K (coefficientError hA a ε * M) A)
      (𝓝[≥] 0) (𝓝 0) := by
    have h := (gronwallBound_continuous_ε 0 K A).tendsto (0 * M) |>.comp
      ((coefficientError_tendsto hA a).mul_const M)
    simpa only [Function.comp_def, zero_mul, gronwallBound_ε0_δ0] using h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  filter_upwards [he.eventually (eventually_lt_nhds hη), Icc_mem_nhdsGE hε₀] with ε hε hεI
  intro t ht
  rw [dist_eq_norm, norm_sub_rev]
  exact (hb ε hεI t ht).trans_lt hε

theorem ground_zero_eq_baseline : EqOn (ground IntervalBaseline.length_pos 2 0).value
    IntervalBaseline.phi (Icc 0 4) := by
  have hbase : mixedValue IntervalBaseline.length_pos 2 0 0 = IntervalBaseline.eigenvalue := by
    unfold mixedValue
    rw [baseline_boundedDensity]
    exact IntervalBaseline.mixedValue_eq
  have heq := ground_equation IntervalBaseline.length_pos 2 0
  simp only [mul_zero, zero_mul, add_zero, hbase] at heq
  obtain ⟨r, hr⟩ := IntervalBaseline.classical_mixed_spanned _
    (ground IntervalBaseline.length_pos 2 0).smooth heq (ground IntervalBaseline.length_pos 2 0).left_zero
  have hnorm := hr (by norm_num : (4 : ℝ) ∈ Icc 0 4)
  change (ground IntervalBaseline.length_pos 2 0).value 4 = r * IntervalBaseline.phi 4 at hnorm
  rw [(ground IntervalBaseline.length_pos 2 0).normalized, IntervalBaseline.phi_right, mul_one] at hnorm
  intro t ht
  simpa only [← hnorm, one_mul] using hr ht

theorem ground_zero_derivative_eq_baseline : EqOn
    (derivWithin (ground IntervalBaseline.length_pos 2 0).value (Icc 0 4))
    (deriv IntervalBaseline.phi) (Icc 0 4) := by
  intro t ht
  rw [derivWithin_congr ground_zero_eq_baseline (ground_zero_eq_baseline ht)]
  exact ConstantDrift.global_derivWithin IntervalBaseline.length_pos
    (IntervalBaseline.phi_smooth.differentiable (by simp)) ht

theorem ground_c1_tendsto_baseline : TendstoUniformlyOn
    (fun ε => groundState IntervalBaseline.length_pos 2 ε)
    (fun t => (IntervalBaseline.phi t, deriv IntervalBaseline.phi t)) (𝓝[≥] 0) (Icc 0 4) := by
  apply (groundState_tendstoUniformlyOn IntervalBaseline.length_pos 2).congr_right
  intro t ht
  exact Prod.ext (ground_zero_eq_baseline ht) (ground_zero_derivative_eq_baseline ht)

theorem ground_value_tendsto_baseline : TendstoUniformlyOn
    (fun ε => (ground IntervalBaseline.length_pos 2 ε).value) IntervalBaseline.phi (𝓝[≥] 0) (Icc 0 4) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ground_c1_tendsto_baseline η hη] with ε hε
  intro t ht
  have h := hε t ht
  change max (dist (IntervalBaseline.phi t) ((ground IntervalBaseline.length_pos 2 ε).value t)) _ < η at h
  exact (le_max_left _ _).trans_lt h

theorem ground_derivative_tendsto_baseline : TendstoUniformlyOn
    (fun ε => derivWithin (ground IntervalBaseline.length_pos 2 ε).value (Icc 0 4))
    (deriv IntervalBaseline.phi) (𝓝[≥] 0) (Icc 0 4) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ground_c1_tendsto_baseline η hη] with ε hε
  intro t ht
  have h := hε t ht
  change max _ (dist (deriv IntervalBaseline.phi t)
    (derivWithin (ground IntervalBaseline.length_pos 2 ε).value (Icc 0 4) t)) < η at h
  exact (le_max_right _ _).trans_lt h

end HotSpots.IntervalPerturbation
