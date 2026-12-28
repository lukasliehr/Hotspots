import HotSpots.Core.Normalization.GaussianBallOULipschitz

/-! Uniform mixing of Lipschitz data for the actual Gaussian-ball heat, with its dimension dependence explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.GaussianBall
open WeightedSobolev

theorem actual_transverse_lipschitz_mixing (k : ℕ) (L : ℝ≥0)
    (g : C(closure (ouDomain (k + 1)), ℝ)) (hg : LipschitzWith L g) (t : ℝ≥0) :
    letI : CompactSpace (closure (ouDomain (k + 1))) :=
      isCompact_iff_compactSpace.mp (ouDomain_bounded (k + 1)).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict (ouDomain (k + 1))) :=
      ⟨by simpa using (ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
    let W := ouWeight (n := k + 1) (by omega)
    let f := closureInput W (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1)) g
    ∀ᵐ y ∂W.measure,
      ‖neumannHeat W (by omega) (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1))
          (ouDomain_convex (k + 1)) (ouDomain_nonempty (by omega)) t f y - ∫ x, f x ∂W.measure‖ ≤
        4 * (L : ℝ) * Real.sqrt (k + 1 : ℝ) * Real.exp (-2 * (t : ℝ)) := by
  let n := k + 1
  have hn : 0 < n := by simp [n]
  let D := ouDomain n
  let W := ouWeight hn
  have ho := ouDomain_open n
  have hb := ouDomain_bounded n
  have hc := ouDomain_convex n
  have hne := ouDomain_nonempty hn
  letI : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  letI : IsProbabilityMeasure W.measure := by dsimp only [W, ouWeight, ouDomain]; infer_instance
  let f := closureInput W ho hb g
  let Q := neumannHeat W hn ho hb hc hne t f
  obtain ⟨F, he, hLip⟩ := actual_transverse_ou_lipschitz k L g hg t
  have heF : closureInput W ho hb F = Q := he
  have hrep : Q =ᵐ[W.measure] closureExtend F := by
    rw [← heF]
    exact closureInput_ae W ho hb F
  have hFLip : LipschitzOnWith ⟨(L : ℝ) * Real.exp (-2 * (t : ℝ)), by positivity⟩
      (closureExtend F) (closure D) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [closureExtend_apply _ hx, closureExtend_apply _ hy]
    exact hLip.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  have hi : Integrable (closureExtend F) W.measure := ((Lp.memLp Q).integrable (by norm_num)).congr hrep
  have hs : ∀ᵐ x ∂W.measure, x ∈ closure D :=
    W.ae_iff.mpr ((ae_restrict_mem ho.measurableSet).mono fun _ hx => subset_closure hx)
  have hdiam : ∀ x ∈ closure D, ∀ y ∈ closure D, dist x y ≤ 4 * Real.sqrt (n : ℝ) := by
    intro x hx y hy
    have hxR : ‖x‖ ≤ radius n := by
      have hh : x ∈ closedBall (0 : Space n) (radius n) := by
        rw [← closure_ball (0 : Space n) (radius_pos hn).ne']
        exact hx
      exact mem_closedBall_zero_iff.mp hh
    have hyR : ‖y‖ ≤ radius n := by
      have hh : y ∈ closedBall (0 : Space n) (radius n) := by
        rw [← closure_ball (0 : Space n) (radius_pos hn).ne']
        exact hy
      exact mem_closedBall_zero_iff.mp hh
    calc
      dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ radius n + radius n := add_le_add hxR hyR
      _ = _ := by simp only [radius]; ring
  have hmean : (∫ x, closureExtend F x ∂W.measure) = ∫ x, f x ∂W.measure :=
    (integral_congr_ae hrep.symm).trans (neumannHeat_integral W hn ho hb hc hne t f)
  filter_upwards [hrep, hs] with y hy hyD
  have hh := norm_sub_integral_le_of_lipschitzOn hi hs hFLip hdiam hyD
  rw [hmean] at hh
  change ‖Q y - ∫ x, f x ∂W.measure‖ ≤ _
  rw [hy]
  exact hh.trans_eq (by
    change ((L : ℝ) * Real.exp (-2 * (t : ℝ))) * (4 * Real.sqrt ((k + 1 : ℕ) : ℝ)) =
      4 * (L : ℝ) * Real.sqrt ((k : ℝ) + 1) * Real.exp (-2 * (t : ℝ))
    rw [Nat.cast_add, Nat.cast_one]
    ring)

end HotSpots.GaussianBall
