import HotSpots.Core.Interval.IntervalGroundConvergence
import HotSpots.Core.SpectralGap.IntervalGroundFluxComparison

/-! Common value and Lipschitz bounds for the endpoint-normalized interval profiles. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.CoreMixed

theorem profile_monotone {A : ℝ} (hA : 0 < A) (ε : ℝ) : MonotoneOn (profile hA ε) (Icc 0 A) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 A) (profile_smooth hA ε).continuousOn
    (f' := slope hA ε)
  · intro t ht
    rw [interior_Icc] at ht ⊢
    exact (profile_derivative hA ε ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (slope_positive hA ε ⟨ht.1.le, ht.2⟩).le

theorem profile_bounds {A : ℝ} (hA : 0 < A) (ε : ℝ) {x : ℝ} (hx : x ∈ Icc 0 A) :
    0 ≤ profile hA ε x ∧ profile hA ε x ≤ 1 := by
  have hmono := profile_monotone hA ε
  constructor
  · have hh := hmono (by exact ⟨le_rfl, hA.le⟩) hx hx.1
    rwa [profile_zero] at hh
  · have hh := hmono hx (by exact ⟨hA.le, le_rfl⟩) hx.2
    have hend : profile hA ε A = 1 := (IntervalPerturbation.ground hA 2 ε).normalized
    rwa [hend] at hh

theorem profile_uniform_lipschitz : ∃ (ε₀ : ℝ) (C : ℝ≥0), 0 < ε₀ ∧ 0 < C ∧
    ∀ ε ∈ Icc 0 ε₀,
      LipschitzOnWith C (profile IntervalBaseline.length_pos ε) (Icc 0 4) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (IntervalPerturbation.groundState_continuous IntervalBaseline.length_pos 2 0)
  let C := max M 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hclose := Metric.tendstoUniformlyOn_iff.mp
    (IntervalPerturbation.groundState_tendstoUniformlyOn IntervalBaseline.length_pos 2) 1 zero_lt_one
  obtain ⟨ε₀, hε₀, hsmall⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hclose
  refine ⟨ε₀, ⟨C, hC.le⟩, hε₀, hC, ?_⟩
  intro ε hε
  apply (convex_Icc (0 : ℝ) 4).lipschitzOnWith_of_nnnorm_derivWithin_le
    ((profile_smooth IntervalBaseline.length_pos ε).differentiableOn (by norm_num))
  intro x hx
  change ‖slope IntervalBaseline.length_pos ε x‖ ≤ C
  have hh := hsmall hε x hx
  have hb := hM x hx
  have hs : ‖slope IntervalBaseline.length_pos ε x‖ ≤
      ‖IntervalPerturbation.groundState IntervalBaseline.length_pos 2 ε x‖ :=
    norm_snd_le (IntervalPerturbation.groundState IntervalBaseline.length_pos 2 ε x)
  have hdist : dist (IntervalPerturbation.groundState IntervalBaseline.length_pos 2 ε x)
      (IntervalPerturbation.groundState IntervalBaseline.length_pos 2 0 x) < 1 := by
    simpa only [dist_comm] using hh
  have hnorm := norm_le_norm_add_norm_sub
    (IntervalPerturbation.groundState IntervalBaseline.length_pos 2 0 x)
    (IntervalPerturbation.groundState IntervalBaseline.length_pos 2 ε x)
  rw [← dist_eq_norm] at hnorm
  dsimp only [C]
  linarith [le_max_left M 0]

end HotSpots.CoreMixed
