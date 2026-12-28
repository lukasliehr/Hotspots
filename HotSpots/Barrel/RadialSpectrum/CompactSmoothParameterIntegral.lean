import HotSpots.Definitions
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integrating a smooth ambient function over a compact parameter space
preserves every finite differentiability order. All derivative bounds come
from compactness on an actual neighborhood of the parameter point. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace HotSpots.CompactParameter

variable {α : Type*} [TopologicalSpace α] [CompactSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
  {e : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem continuous_integral {F : H × α → V} (hF : Continuous F) :
    Continuous (fun x => ∫ a, F (x, a) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  obtain ⟨C, hC⟩ := (((isCompact_closedBall x₀ 1).prod isCompact_univ).image hF).isBounded.exists_norm_le
  apply continuousAt_of_dominated (bound := fun _ => C)
  · exact Eventually.of_forall fun x => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    exact Eventually.of_forall fun a => hC _ (mem_image_of_mem F ⟨ball_subset_closedBall hx, mem_univ a⟩)
  · exact integrable_const C
  · exact Eventually.of_forall fun a => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

def baseDerivative (F : H × Space e → V) (q : H × Space e) : H →L[ℝ] V :=
  (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ (H) (Space e))

omit [CompleteSpace V] in
theorem baseDerivative_continuous {F : H × Space e → V} (hF : ContDiff ℝ 1 F) :
    Continuous (baseDerivative F) :=
  (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const

omit [CompleteSpace V] in
theorem baseDerivative_hasFDerivAt {F : H × Space e → V} (hF : Differentiable ℝ F)
    (x : H) (y : Space e) :
    HasFDerivAt (fun z => F (z, y)) (baseDerivative F (x, y)) x := by
  have hg : HasFDerivAt (fun z : H => (z, y)) (ContinuousLinearMap.inl ℝ (H) (Space e)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x)
  exact (hF (x, y)).hasFDerivAt.comp x hg

omit [CompleteSpace V] in
theorem hasFDerivAt_integral {F : H × Space e → V} (hF : ContDiff ℝ 1 F)
    {i : α → Space e} (hi : Continuous i) (x₀ : H) :
    HasFDerivAt (fun x => ∫ a, F (x, i a) ∂μ) (∫ a, baseDerivative F (x₀, i a) ∂μ) x₀ := by
  have hc : Continuous (fun q : H × α => baseDerivative F (q.1, i q.2)) :=
    (baseDerivative_continuous hF).comp (continuous_fst.prodMk (hi.comp continuous_snd))
  obtain ⟨C, hC⟩ := (((isCompact_closedBall x₀ 1).prod isCompact_univ).image hc).isBounded.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball x₀ 1) (bound := fun _ => C) (Metric.ball_mem_nhds x₀ zero_lt_one)
  · exact Eventually.of_forall fun x => (hF.continuous.comp (continuous_const.prodMk hi)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk hi)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro a x hx
    have hh : (x, a) ∈ closedBall x₀ 1 ×ˢ (univ : Set α) :=
      ⟨ball_subset_closedBall hx, mem_univ a⟩
    exact hC _ (mem_image_of_mem (fun q : H × α => baseDerivative F (q.1, i q.2)) hh)
  · exact integrable_const C
  · exact Eventually.of_forall fun a x _ => baseDerivative_hasFDerivAt (hF.differentiable one_ne_zero) x (i a)

theorem contDiff_integral_nat (n : ℕ) {F : H × Space e → V} (hF : ContDiff ℝ n F)
    {i : α → Space e} (hi : Continuous i) : ContDiff ℝ n (fun x => ∫ a, F (x, i a) ∂μ) := by
  induction n generalizing V with
  | zero =>
    apply contDiff_zero.mpr
    exact continuous_integral μ (hF.continuous.comp (continuous_fst.prodMk (hi.comp continuous_snd)))
  | succ n ih =>
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun x => ∫ a, baseDerivative F (x, i a) ∂μ, ?_, ?_⟩
    · apply ih
      exact (hF.fderiv_right (by simp)).clm_comp contDiff_const
    · exact hasFDerivAt_integral μ (hF.of_le (by simp)) hi

theorem contDiff_integral {F : H × Space e → V} (hF : ContDiff ℝ ∞ F)
    {i : α → Space e} (hi : Continuous i) : ContDiff ℝ ∞ (fun x => ∫ a, F (x, i a) ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  exact contDiff_integral_nat μ n (contDiff_infty.mp hF n) hi

end HotSpots.CompactParameter
