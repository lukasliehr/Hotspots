import HotSpots.Sobolev.Calculus.SobolevLimit

/-! Uniform convergence on a finite-volume set implies convergence in the actual L² norm. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology

namespace HotSpots.Sobolev

theorem integral_error_of_uniform {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} {K : Set α}
    (hK : MeasurableSet K) [IsFiniteMeasure (μ.restrict K)] {l : Filter ι}
    {u : ι → α → E} {F : α → E}
    (hu : ∀ i, MemLp (u i) 2 (μ.restrict K)) (hF : MemLp F 2 (μ.restrict K))
    (ht : TendstoUniformlyOn u F l K) :
    Tendsto (fun i => ∫ x in K, ‖u i x - F x‖ ^ 2 ∂μ) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let mass : ℝ := (μ.restrict K).real univ
  have hm : 0 ≤ mass := measureReal_nonneg
  let b : ℝ := Real.sqrt (ε / (mass + 1))
  have hb : 0 < b := Real.sqrt_pos.mpr (div_pos hε (by positivity))
  have hsq : b ^ 2 * (mass + 1) = ε := by
    rw [show b ^ 2 = ε / (mass + 1) from Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  have hsmall : b ^ 2 * mass < ε := by nlinarith [sq_pos_of_pos hb]
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht b hb] with i hi
  have hbound : (∫ x in K, ‖u i x - F x‖ ^ 2 ∂μ) ≤ b ^ 2 * mass := by
    have h := integral_mono_ae ((hu i).sub hF).norm.integrable_sq (integrable_const (b ^ 2))
      ((ae_restrict_mem hK).mono fun x hx => by
        have hx' : ‖u i x - F x‖ < b := by simpa only [dist_eq_norm, norm_sub_rev] using hi x hx
        exact (sq_le_sq₀ (norm_nonneg _) hb.le).mpr hx'.le)
    simpa only [integral_const, smul_eq_mul, mul_comm, Pi.sub_apply] using h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  exact hbound.trans_lt hsmall

theorem toLp_tendsto_of_uniform {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} {K : Set α}
    (hK : MeasurableSet K) [IsFiniteMeasure (μ.restrict K)] {l : Filter ι}
    {u : ι → α → E} {F : α → E}
    (hu : ∀ i, MemLp (u i) 2 (μ.restrict K)) (hF : MemLp F 2 (μ.restrict K))
    (ht : TendstoUniformlyOn u F l K) :
    Tendsto (fun i => (hu i).toLp (u i)) l (𝓝 (hF.toLp F)) :=
  toLp_tendsto_of_integral_error hu hF (integral_error_of_uniform hK hu hF ht)

end HotSpots.Sobolev
