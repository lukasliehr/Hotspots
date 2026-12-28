import HotSpots.Barrel.RadialSpectrum.CompactSmoothParameterIntegral

/-! Smooth integration against a finite measure supported in a compact set.
The parameter can be any finite-dimensional real normed space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace HotSpots.CompactSupported

variable {e : ℕ} {μ : Measure (Space e)} [IsFiniteMeasure μ]
  {K : Set (Space e)} (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

include hK hμ

theorem integrable {f : Space e → V} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (hμ.mono fun y hy => hC y hy)

theorem continuous_integral {F : H × Space e → V} (hF : Continuous F) :
    Continuous (fun x => ∫ y, F (x, y) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  obtain ⟨C, hC⟩ := (((isCompact_closedBall x₀ 1).prod hK).image hF).isBounded.exists_norm_le
  apply continuousAt_of_dominated (bound := fun _ => C)
  · exact Eventually.of_forall fun x => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    exact hμ.mono fun y hy => hC _ (mem_image_of_mem F ⟨ball_subset_closedBall hx, hy⟩)
  · exact integrable_const C
  · exact Eventually.of_forall fun y => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem hasFDerivAt_integral {F : H × Space e → V} (hF : ContDiff ℝ 1 F) (x₀ : H) :
    HasFDerivAt (fun x => ∫ y, F (x, y) ∂μ)
      (∫ y, CompactParameter.baseDerivative F (x₀, y) ∂μ) x₀ := by
  have hc := CompactParameter.baseDerivative_continuous hF
  obtain ⟨C, hC⟩ := (((isCompact_closedBall x₀ 1).prod hK).image hc).isBounded.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball x₀ 1) (bound := fun _ => C) (Metric.ball_mem_nhds x₀ zero_lt_one)
  · exact Eventually.of_forall fun x => (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact integrable hK hμ (hF.continuous.comp (continuous_const.prodMk continuous_id))
  · exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact hμ.mono fun y hy x hx => hC _
      (mem_image_of_mem (CompactParameter.baseDerivative F) ⟨ball_subset_closedBall hx, hy⟩)
  · exact integrable_const C
  · exact Eventually.of_forall fun y x _ =>
      CompactParameter.baseDerivative_hasFDerivAt (hF.differentiable one_ne_zero) x y

theorem contDiff_integral_nat (n : ℕ) {F : H × Space e → V} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun x => ∫ y, F (x, y) ∂μ) := by
  induction n generalizing V with
  | zero => exact contDiff_zero.mpr (continuous_integral hK hμ hF.continuous)
  | succ n ih =>
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun x => ∫ y, CompactParameter.baseDerivative F (x, y) ∂μ, ?_, ?_⟩
    · apply ih
      exact (hF.fderiv_right (by simp)).clm_comp contDiff_const
    · exact hasFDerivAt_integral hK hμ (hF.of_le (by simp))

theorem contDiff_integral {F : H × Space e → V} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => ∫ y, F (x, y) ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  exact contDiff_integral_nat hK hμ n (contDiff_infty.mp hF n)

end HotSpots.CompactSupported
