import HotSpots.Foundations.NeumannHeatScaling
import HotSpots.Foundations.ActualNeumannGradient
import HotSpots.Foundations.HeatTwoInfinity
import HotSpots.Foundations.ConvexLocalVolume

/-! Actual L2-to-essential-supremum and closure Lipschitz smoothing
without a probability-normalization assumption. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem exists_actual_neumann_smoothing_bound (t : ℝ≥0) (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : ScalarL2 W,
      ∀ᵐ x ∂W.measure, ‖neumannHeat W hd ho hb hc hn t f x‖ ≤ B * ‖f‖ := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hD : volume.restrict D ≠ 0 := open_domain_measure_ne_zero ho hn
  let V := W.normalize hD
  obtain ⟨a, ha, r, R, hr, hrR, hi, hout⟩ := ConvexDomain.exists_inner_outer_balls ho hb hn
  let A := ConvexDomain.heatSmoothingConstant W r R * Real.exp (t : ℝ) *
    (t : ℝ) ^ (-(d : ℝ) / 4)
  let B := |A| * ‖(W.changeL2 (E := ℝ) V).toContinuousLinearMap‖
  refine ⟨B, mul_nonneg (abs_nonneg _) (norm_nonneg _), ?_⟩
  intro f
  have hh := neumannHeat_two_infinity W hd hD ho hb hc hn hr hrR hi hout t ht (W.changeL2 V f)
  have he := neumannHeat_normalize W hD hd ho hb hc hn t f
  change W.changeL2 V (neumannHeat W hd ho hb hc hn t f) =
    neumannHeat V hd ho hb hc hn t (W.changeL2 V f) at he
  rw [← he] at hh
  have hrp := W.changeL2_ae V (neumannHeat W hd ho hb hc hn t f)
  apply W.ae_iff.mpr
  filter_upwards [V.ae_iff.mp hh, V.ae_iff.mp hrp] with x hx heq
  rw [heq] at hx
  have hnorm := (W.changeL2 V).toContinuousLinearMap.le_opNorm f
  change ‖W.changeL2 V f‖ ≤ ‖(W.changeL2 (E := ℝ) V).toContinuousLinearMap‖ * ‖f‖ at hnorm
  exact hx.trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _)).trans
    (by simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_left hnorm (abs_nonneg A)))

theorem actual_neumann_heat_smoothing_memLp_top (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    MemLp (neumannHeat W hd ho hb hc hn t f) (⊤ : ENNReal) W.measure := by
  obtain ⟨B, _, hB⟩ := exists_actual_neumann_smoothing_bound W hd ho hb hc hn t ht
  exact OrderL2.memLp_top_of_ae_norm_bound _ _ (hB f)

theorem neumannHeat_semigroup (t s : ℝ≥0) (f : ScalarL2 W) :
    neumannHeat W hd ho hb hc hn (t + s) f =
      neumannHeat W hd ho hb hc hn t (neumannHeat W hd ho hb hc hn s f) := by
  unfold neumannHeat
  rw [Variational.heatOperator_add]
  rfl

theorem exists_actual_neumann_closure_smoothing
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    (t : ℝ≥0) (ht : 0 < t) :
    ∃ B : ℝ, ∃ hB : 0 ≤ B, ∀ f : ScalarL2 W,
      ClosureLipschitz W
        ⟨B * ‖f‖ / Real.sqrt (2 * ((t / 2 : ℝ≥0) : ℝ)), by
          apply div_nonneg
          · exact mul_nonneg hB (norm_nonneg _)
          · exact Real.sqrt_nonneg _⟩
        (B * ‖f‖) (neumannHeat W hd ho hb hc hn t f) := by
  have ht2 : 0 < t / 2 := half_pos ht
  obtain ⟨B, hB, hbound⟩ := exists_actual_neumann_smoothing_bound W hd ho hb hc hn (t / 2) ht2
  refine ⟨B, hB, ?_⟩
  intro f
  have h := convex_potential_heat_lipschitz W hd ho hb hc hn (smoothHeatPremise d hd)
    hL hUc hw (t / 2) ht2 (neumannHeat W hd ho hb hc hn (t / 2) f)
    (mul_nonneg hB (norm_nonneg f)) (hbound f)
  have he := neumannHeat_semigroup W hd ho hb hc hn (t / 2) (t / 2) f
  rw [add_halves] at he
  rwa [← he] at h

end HotSpots.WeightedSobolev
